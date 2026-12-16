import Rule30.ForwardLoomSpindleVeto

/-! Quiet three-register gates. The rolling NAND directly shifts
(b,c,NAND(a,b)) into the same three sites. The slower Bobbin
construction below uses the other gates to preserve a third
independent bit while evaluating the first two records. -/
namespace Rule30.ForwardLoom.Spindle.Circuit
open HiddenTile.Holly (Phase cost)
open HiddenTile.Holly.Home.Nine
open Bobbin (stride)

inductive Gate where
  | pair | cycle | merge | relay | publish | load | shift | flip
  deriving DecidableEq, Repr

def nand (a b : Bool) := !(a && b)

def change (g : Gate) (s : Slots) : Slots :=
  match g with
  | .pair => ⟨s.b,!s.a,s.c⟩
  | .cycle => ⟨s.b,s.a ^^ s.b,s.c⟩
  | .merge => ⟨s.a || s.b,s.a,s.c⟩
  | .relay =>
      if !s.a && s.b then ⟨s.c,!s.c,!s.c⟩ else ⟨s.a,s.c,s.a⟩
  | .publish =>
      if !s.a && s.b then ⟨s.c,!s.c,false⟩ else ⟨!s.c,false,s.a⟩
  | .load =>
      if s.b then ⟨s.a && !s.c,!(s.a && s.c),(!s.a && !s.c)⟩ else ⟨s.c,!s.a,true⟩
  | .shift => ⟨s.b,s.c,nand s.a s.b⟩
  | .flip => ⟨!s.b,s.c,nand s.a s.b⟩

def command : Gate → List Nat
  | .pair => [1,1,4,4,4,0,20]
  | .cycle => [1,1,20,2,0,6,4]
  | .merge => [4,8,1,13,3,16,11]
  | .relay => [4,1,6,2,6,0,20]
  | .publish => [6,23,6,2,3,6,2]
  | .load => [0,0,4,4,6,8,8]
  | .shift => [20,25,6,6,3,8,11]
  | .flip => [23,26,1,11,1,11,26]

def op : Nat → Op
  | 13 => ⟨false,[0],[2,0],by decide⟩
  | k => Nand.extra k

abbrev Program := Nat → Gate
def word (g : Gate) : Feed := fun j => op (command g)[j]!
def supplyAt (p : Program) : Feed := fun n => word (p (n/7)) (n%7)
def eval (p : Program) (s : Slots) : Nat → Slots
  | 0 => s
  | n+1 => change (p n) (eval p s n)

def Loaded (x : Row) (p : Program) (s : Slots) :=
  Aligned x (supplyAt p) 0 (code s)

variable {x : Row} {p : Program} {s : Slots} {n : Nat}

set_option maxHeartbeats 6000000

theorem step (g : Gate) (s : Slots) : state (word g) 0 (code s) 7=code (change g s) := by
  rcases s with ⟨a,b,c⟩
  cases g <;> cases a <;> cases b <;> cases c <;> decide +kernel

theorem quiet (p : Program) (n : Nat) : cost (supplyAt p n).pre<5 := by
  have l (g : Gate) : ∀j : Fin 7,cost (word g j.val).pre<5 := by cases g <;> decide +kernel
  exact l _ ⟨n%7,by omega⟩

theorem block (p : Program) (k : Nat) (s : Slots) :
    state (supplyAt p) (7*k) (code s) 7=code (change (p k) s) := by
  have e (n : Nat) (l : n≤7) :
      state (supplyAt p) (7*k) (code s) n=state (word (p k)) 0 (code s) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [state,state,ih (by omega),supplyAt,
        show (7*k+n)/7=k by omega,show (7*k+n)%7=n by omega,Nat.zero_add]
  exact (e 7 (by decide)).trans (step _ _)

theorem computed (p : Program) (s : Slots) (k : Nat) :
    state (supplyAt p) 0 (code s) (7*k)=code (eval p s k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,HiddenTile.Holly.Home.Nine.Program.combine,Nat.zero_add,
      ih,block,eval]

theorem Loaded.atBlock (g : Loaded x p s) (k : Nat) :
    Aligned (run x (stride*k)) (supplyAt p) (7*k) (code (eval p s k)) := by
  have h := Aligned.after g (7*k)
  rwa [orbit,Nat.zero_add,computed,show period*(7*k)=stride*k by unfold period stride;omega] at h

theorem Loaded.read (g : Loaded x p s) (k : Nat) :
    Spindle.read (run x (stride*k))=eval p s k := Nand.output (g.atBlock k)

theorem Loaded.silent (g : Loaded x p s) (t : Nat) :
    ¬found x t ∧ ¬detector.fires (run x t) := by
  have h : ¬found x t := by
    intro u
    obtain ⟨k,_,w⟩ := (Aligned.decode g t).mp u
    exact (Nat.ne_of_lt (quiet p k)) w.1
  exact ⟨h,fun u => h (confirmed u)⟩

theorem Loaded.nand (g : Loaded x p s) (k : Nat) (h : p k=.shift) :
    let y := run x (stride*k)
    let z := run x (stride*(k+1))
    z 4=y 6 ∧ z 6=y 7 ∧ z 7=Circuit.nand (y 4) (y 6) := by
  have e : Spindle.read (run x (stride*(k+1)))=change .shift (Spindle.read (run x (stride*k))) := by
    rw [g.read,g.read,eval,h]
  have u {y z : Row} (h : Spindle.read z=change .shift (Spindle.read y)) :
      z 4=y 6 ∧ z 6=y 7 ∧ z 7=Circuit.nand (y 4) (y 6) :=
    ⟨congrArg Slots.a h,congrArg Slots.b h,congrArg Slots.c h⟩
  exact u e

end Rule30.ForwardLoom.Spindle.Circuit
