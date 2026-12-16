import Rule30.TagRelayApexCommand

/-! An unbounded sequence of stationary commands on one Rule 30
row. A finite western suffix depends only on commands whose total
cost covers that suffix. No periodicity of this limit is assumed. -/
namespace Rule30.TagRelay.Apex.Stream
open HiddenTile.Holly.Home.Sixteen (Nibble Ready place placed)
open Routing.Op (LeftEq)

abbrev Program := Nat → Command

def take (p : Program) (i : Nat) : Nat → List Command
  | 0 => []
  | n+1 => p i :: take p (i+1) n

def size (p : Program) (i n : Nat) := Sequence.size (take p i n)
def prefixRow (p : Program) (i n : Nat) (y : Row) := Sequence.lay (take p i n) y

def tape (p : Program) (i : Nat) : Row := fun j =>
  if j<0 then prefixRow p i (-j).toNat (fun _ => false) j else false

def clock (p : Program) : Nat → Nat
  | 0 => 0
  | n+1 => clock p n+(p n).cost

def state (p : Program) (i : Nibble) : Nat → Nibble
  | 0 => i
  | n+1 => (p n).state (state p i n)

def input (p : Program) (i : Nibble) := place (tape p 0) i

theorem take_add (p : Program) (i n m : Nat) :
    take p i (n+m)=take p i n++take p (i+n) m := by
  induction n generalizing i with
  | zero => simp [take]
  | succ n ih =>
    rw [Nat.succ_add,take,take,ih,List.cons_append,show i+1+n=i+(n+1) by omega]

theorem size_ge (p : Program) (i n : Nat) : n≤size p i n := by
  induction n generalizing i with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have h : size p i (n+1)=(p i).cost+size p (i+1) n := rfl
    have := (p i).positive
    have := ih (i+1)
    omega

theorem clock_eq (p : Program) (n : Nat) : clock p n=size p 0 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [clock,ih,size,size,take_add,Sequence.size_append]
    simp [take,Sequence.size]

theorem stable (p : Program) (i n m : Nat) (x y : Row) (j : Int) (l : j<0)
    (a : -j≤↑(size p i n)) (b : -j≤↑(size p i m)) :
    prefixRow p i n x j=prefixRow p i m y j := by
  induction n generalizing i m j with
  | zero =>
    change -j≤↑(0:Nat) at a
    omega
  | succ n ih =>
    cases m with
    | zero =>
      change -j≤↑(0:Nat) at b
      omega
    | succ m =>
      change -j≤↑((p i).cost+size p (i+1) n) at a
      change -j≤↑((p i).cost+size p (i+1) m) at b
      apply (p i).same l
      intro r q s
      exact ih _ _ _ s (by omega) (by omega)

theorem stencil (p : Program) (i n : Nat) (y : Row) (j : Int) (l : j<0)
    (a : -j≤↑(size p i n)) : tape p i j=prefixRow p i n y j := by
  rw [tape,if_pos l]
  exact stable p _ _ _ _ _ j l (by have := size_ge p i (-j).toNat;omega) a

theorem installed (p : Program) (i : Nat) :
    LeftEq (tape p i) ((p i).tape (tape p (i+1))) := by
  intro j l
  let n := (-j).toNat
  rw [stencil p i (n+1) (fun _ => false) j l
    (by have := size_ge p i (n+1);unfold n at *;omega)]
  apply (p i).same l
  intro r a b
  exact (stencil p (i+1) n _ r b
    (by have := size_ge p (i+1) n;unfold n at *;omega)).symm

theorem resume {p : Program} {i : Nibble} {x : Row} (g : Ready x (tape p 0) i) (n : Nat) :
    Ready (run x (clock p n)) (tape p n) (state p i n) := by
  induction n with
  | zero => exact g
  | succ n ih =>
    rw [clock,state,run_add]
    exact (p n).send ⟨ih.base.trans (installed p n),ih.word⟩

theorem execute (p : Program) (i : Nibble) (n : Nat) :
    Ready (run (input p i) (clock p n)) (tape p n) (state p i n) :=
  resume (placed _ _) n

theorem independent (p : Program) (i k : Nibble) (n : Nat) (j : Int) (l : j<0) :
    run (input p i) (clock p n) j=run (input p k) (clock p n) j :=
  ((execute p i n).base _ l).trans ((execute p k n).base _ l).symm

theorem next (p : Program) (i : Nibble) (n : Nat) :
    Ready (run (input p i) (clock p n)) ((p n).tape (tape p (n+1))) (state p i n) :=
  ⟨(execute p i n).base.trans (installed p n),(execute p i n).word⟩

end Rule30.TagRelay.Apex.Stream
