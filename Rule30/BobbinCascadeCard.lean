import Rule30.BobbinCascadeClock

namespace Rule30.ForwardLoom.Bobbin.Fifo.Cascade
open Action (act below)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

/-- A bit in five high positions. -/
def card (b : Bool) : Tape :=
  if b then [3,0,4,1,4] else [3,0,1,4,4]

abbrev Phase := Digit × Digit
def pair (s : Phase) : Tape := [s.1,s.2]
def up (s : Phase) : Phase :=
  (s.1+1, (send s.2 (send s.1 (card false)).ones).write)
def visitAt (s : Phase) : Nat → Phase
  | 0 => s
  | n+1 => up (visitAt s n)

theorem independent (s : Phase) (b : Bool) :
    act (card b) (pair s)=pair (up s) := by cases s; decide +revert

theorem fifth (s : Phase) : visitAt s 5=(s.1,s.2+1) := by cases s; decide +revert +kernel

theorem later (s : Phase) (i j : Nat) :
    visitAt s (i+j)=visitAt (visitAt s i) j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,visitAt,ih,visitAt]

theorem period (s : Phase) (n : Nat) :
    visitAt s (n+25)=visitAt s n := by
  have e (x : Digit) : x+1+1+1+1+1=x := by decide +revert
  rw [show n+25=n+5+5+5+5+5 by omega]
  simp only [later,fifth,e]

def child (s : Phase) (b : Bool) := below (card b) (pair s)

def label (s : Phase) (b : Bool) := (child s b).take 4
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
theorem wide (s : Phase) (b : Bool) : 4≤(child s b).length := by cases s; decide +revert

theorem separate (s t : Phase) (a b : Bool) :
    label s a=label t b → s=t ∧ a=b := by cases s; cases t; decide +revert +kernel

end Rule30.ForwardLoom.Bobbin.Fifo.Cascade
