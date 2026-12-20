import Rule30.BobbinLogicReturnWeightedScale

/-! A common pair of arithmetic instructions works for every input
length. Each matched data bit executes its instruction. The framing
and mismatch branches are the same as for plain addition. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Weighted.Fold
open HiddenTile.Ivy.Fifo (Word)
open Tail.Mirror (order)
open Drift (Sends)
set_option Elab.async false

structure Op where
  phases : Tape
  mul : Nat
  plus : Nat
  valid : ∀n,Sends phases (Reel.ticks 0 n) phases (Reel.ticks 0 (mul*n))

def eval (a : Op) (n : Nat) := a.mul*n+a.plus

def affine (d : Tail.Factor.ScaleBy) (m : Nat) : Op where
  phases := [2] ++ Tail.Factor.clock d ++ [4]
  mul := Tail.Factor.value d
  plus := m
  valid := by
    intro n
    have a : Sends [2] [0] [2] [2] := ⟨rfl,rfl⟩
    have b : Sends [4] [2] [4] [0] := ⟨rfl,rfl⟩
    have h := (a.thenRun (Tail.Factor.multiply d)).thenRun (Reel.copies b _)
    rw [Reel.ticks,Reel.ticks,Action.rep.mul]
    exact Scale.copies h n

def push (d : Nat) : Op := ⟨timesFive,5,d,multiply⟩

def actionL (a : Op) (u : Tape) := sendL a.phases u
def actionR (a : Op) (v : Tape) := sendR a.phases (Reel.ticks 0 a.plus++v)

theorem move (a : Op) (u v : Tape) (n : Nat) :
    turns (state (actionL a u) n (actionR a v)) a.phases.length=state u (eval a n) v := by
  have h := applied (a.valid n) u (Reel.ticks 0 a.plus++v)
  simpa only [state,mid,actionL,actionR,eval,track,Reel.ticks_add,List.append_assoc] using h

abbrev Program := Bool → Op
variable (f : Program)

def west : Word → Tape → Tape
  | [],u => left false u
  | a::x,u => left true (left a (actionL (f a) (west x u)))

def east : Word → Tape → Tape
  | [],v => right false 0 v
  | b::y,v => right true 0 (right b 0 (actionR (f b) (east y v)))

def start (x y : Word) (u : Tape) (n : Nat) (v : Tape) :=
  state (west f x u) n (east f y v)

def compute : Word → Nat → Nat
  | [],n => n
  | a::x,n => compute x (eval (f a) n)

def span : Word → Word → Nat
  | [],[] => 4
  | [],_::_ => 2
  | _::_,[] => 3
  | a::x,b::y => if a=b then 8+((f a).phases.length+span x y) else if a then 7 else 6

theorem execute (x y : Word) (u : Tape) (n : Nat) (v : Tape) :
    outcome (turns (start f x y u n v) (span f x y)) (state u (compute f x n) v)
      (order x y) := by
  induction x generalizing y n with
  | nil =>
    cases y with
    | nil => exact add false u v n 0
    | cons b y => exact smaller u (right b 0 (actionR (f b) (east f y v))) n 0
  | cons a x ih =>
    cases y with
    | nil => exact larger (left a (actionL (f a) (west f x u))) v n 0
    | cons b y =>
      rw [start,west,east,span,compute]
      by_cases h : a=b
      · subst b
        rw [if_pos rfl,show 8=4+4 by rfl,turns.add,turns.add,turns.add,add,Nat.add_zero,add,
          Nat.add_zero,move]
        cases a <;> exact ih y _
      rw [if_neg h]
      cases a <;> cases b
      · contradiction
      · change outcome (turns _ (4+2)) _ .lt
        rw [turns.add,add,Nat.add_zero]
        exact smaller _ _ _ _
      · change outcome (turns _ (4+3)) _ .gt
        rw [turns.add,add,Nat.add_zero]
        exact larger _ _ _ _
      contradiction

theorem matched (x : Word) (u : Tape) (n : Nat) (v : Tape) :
    turns (start f x x u n v) (span f x x)=state u (compute f x n) v := by
  have a := execute f x x u n v
  rw [(Tail.Mirror.sameOrder _ _).mpr rfl] at a
  exact a

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Weighted.Fold
