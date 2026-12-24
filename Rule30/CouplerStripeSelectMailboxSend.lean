import Rule30.CouplerStripeSelectMailboxCopies
import Rule30.CouplerStripeSelectBankLatchResult

/-! The gate inputs cannot affect either boundary bit before the first contact. This allows one western bank preparation for all four settings. -/
namespace Rule30.WriteChain.Select.Mailbox
open Switch.Register (right Shared Cycle)
open Carrier (ray Agree)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin.Flow
set_option Elab.async false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open Strip.Head.Train.Compare.Order (shift)
open Strip.Head.Train.Compare.Order.Bridge (line Channel)
open Strip.Head.Train.Compare.Order.Bridge.Bank.Fork.Terminal.Twin.Repeat.Live.Merge.Tower.Words.Pin (carry)
namespace Send

def tape (k : Nat) (c : Bool) : Tape := fun i =>
  if i=k then some ⟨c,false,false⟩ else none

def src (k : Nat) (c a b : Bool) := row a b (tape k c)
def gap (k : Nat) := 1-front k

theorem single (k : Nat) (c : Bool) : first (tape k c) k ⟨c,false,false⟩ :=
  ⟨if_pos rfl,fun _ h => if_neg (Nat.ne_of_lt h)⟩

theorem edge (k : Nat) (c a b : Bool) : src k c a b (front k)=c :=
  (operation a b (single k c)).2.1

theorem pair (x : Row) (k t : Nat) :
    line x (gap k) t=(right x t (front k),right x t (front k+1)) := by
  rw [line,Strip.Head.Train.Compare.Order.Bridge.pair,
    Strip.Head.Train.Compare.Order.Bridge.east,Switch.Register.west,Switch.Register.west]
  simp only [shift,gap]
  congr 2 <;> omega

open Strip.Head.Train.Compare.Order.Bridge.Bank in
theorem prior (k t : Nat) (l : t<date k) (a b : Bool) (i : Int)
    (h : i≤front k+1) :
    right (Logic.seed a b) t i=right (Logic.seed false false) t i := by
  rw [Switch.Register.west,Switch.Register.west]
  by_cases p : t<33
  · have g : i+2*↑t<0 := by unfold front at h;omega
    rw [Logic.seed,Logic.seed,Fork.physical,Fork.physical,Fork.tape,Fork.tape,if_pos g,if_pos g]
  have e := (Logic.low a b).after (t-33) (i+2*↑t) (by unfold front at h;unfold date scan at l;omega)
  rw [←Carrier.add,←Carrier.add,show 33+(t-33)=t by omega] at e
  exact e

theorem add (k t : Nat) (c a b : Bool) :
    right (src k c a b) t (front k)=(right (Logic.seed a b) t (front k) ^^ c) := by
  rw [Switch.Register.west,Switch.Register.west]
  apply carry (launch a b (single k c)).2
  rw [show row a b (tape k c) (front k)=c from edge _ _ _ _,
    Logic.blank _ _ _ (Or.inl (by unfold front;omega)),Bool.false_xor]

theorem before (k t : Nat) (l : t<date k) (c a b : Bool) :
    line (src k c a b) (gap k) t=line (src k c false false) (gap k) t := by
  rw [pair,pair,add,add,prior _ _ l _ _ _ (by omega)]
  have e (a b : Bool) := (show Shared (front k+1) (src k c a b) (Logic.seed a b)
    from fun i u => (launch a b (single k c)).2 i (by omega)).after t (front k+1) (by omega)
  rw [e,e,prior _ _ l a b (front k+1) (by omega)]

end Send

end Rule30.WriteChain.Select.Mailbox
