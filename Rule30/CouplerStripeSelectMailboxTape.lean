import Rule30.CouplerStripeSelectMailboxFlight

/-! Each 16-cell slot has a literal occupancy flag and three independent data pins. The first record starts an operation with no condition on any later slot. -/
namespace Rule30.WriteChain.Select.Mailbox
open Switch.Register (right Shared Cycle)
open Carrier (ray Agree)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

abbrev Tape := Nat → Option Data

def field (w : Tape) (d : Nat) : Bool :=
  match w (d/16) with
  | none => false
  | some v => if d%16<4 then (packet v).testBit (3-d%16) else false

def row (a b : Bool) (w : Tape) : Row := fun i =>
  if i≤front 0 then field w (front 0-i).toNat else Logic.seed a b i

def first (w : Tape) (k : Nat) (v : Data) :=
  w k=some v ∧ ∀j : Nat,j<k → w j=none

theorem cells (w : Tape) (a b : Bool) (k : Nat) (i : Nat) (l : i<4) :
    row a b w (front k-3+↑i)=((w k).map packet |>.getD 0).testBit i := by
  rw [row,if_pos (by unfold front;omega),field,
    show (front 0-(front k-3+↑i)).toNat=16*k+(3-i) by unfold front;omega,
    show (16*k+(3-i))/16=k by omega,show (16*k+(3-i))%16=3-i by omega]
  cases w k
  · simp
  simp [show 3-i<4 by omega,show 3-(3-i)=i by omega]

theorem gate (w : Tape) (a b : Bool) :
    row a b w 5=a ∧ row a b w 6=b := by
  rw [row,row,if_neg (by unfold front;omega),if_neg (by unfold front;omega)]
  exact Logic.pins a b

theorem launch (a b : Bool) {w : Tape} {k : Nat} {v : Data} (g : first w k v) :
    incoming (row a b w) a b k v := by
  constructor
  · intro i l
    rw [cells _ _ _ _ i l,g.1];rfl
  intro i l
  rw [row]
  split
  next e =>
    rw [field,g.2 _ (by unfold front at l e ⊢;omega),Logic.blank a b i
      (Or.inl (by unfold front at e;omega))]
  rfl

theorem finite (a b : Bool) (w : Tape) (n : Nat) (e : ∀j,n≤j → w j=none)
    (i : Int) (l : i≤front n ∨ 6<i) : row a b w i=false := by
  rw [row]
  split
  next g =>
    rw [field,e _ (by unfold front at *;omega)]
  exact Logic.blank _ _ _ (by unfold front at *;omega)

theorem empty (a b : Bool) (w : Tape) (e : ∀j,w j=none) :
    row a b w=Logic.seed a b := by
  funext i
  rw [row]
  split
  next g => rw [field,e,Logic.blank a b i (Or.inl (by unfold front at g;omega))]
  rfl

end Rule30.WriteChain.Select.Mailbox
