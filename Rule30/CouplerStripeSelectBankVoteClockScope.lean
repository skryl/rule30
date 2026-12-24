import Rule30.CouplerStripeSelectBankVoteClockTail

/-! The exact physical return law uses a fixed moving window.
The high 28 cells determine the parameter and its return times. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Clock
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right)
attribute [local irreducible] Switch.Register.right

theorem highBound (r : Bool) (t k : Nat) (e : 28≤k) :
    (Select.evolve (tail r) t).testBit k=false := by
  induction t generalizing k with
  | zero =>
    have h : tail r<2^28 := by cases r <;> decide
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) e))
  | succ t ih =>
    rw [Select.evolve,Select.step,Nat.testBit_xor,Nat.testBit_or,
      Nat.testBit_shiftRight,Nat.testBit_shiftRight,ih k e,ih _ (by omega),ih _ (by omega)]
    rfl

variable {x : Row} {z p q r : Bool}

theorem watch (h : Loaded x z p q r) (t i : Nat) :
    right x t (4+↑i)=(Select.evolve (tail r) t).testBit i := by
  refine Select.sound (v:=tail r) (i:=4) (w:=i+2*t+1) ?_ t i (by omega)
  intro k _
  have all : ∀u a b c : Bool,word u a b c >>> 4=tail c := by decide +kernel
  have e := all z p q r
  rw [show (4:Int)+↑k=↑(4+k:Nat) by omega,h,←e,Nat.testBit_shiftRight]

theorem suffix (h : Loaded x z p q r) (t : Nat) (b : Bool) :
    Select.Match (right x t) 4 (tail b) 28 ↔ r=b ∧ t%delay r=0 := by
  rw [←whenTail]
  constructor
  · intro g
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases l : i<28
    · exact (watch h t i).symm.trans (g i l)
    rw [highBound r t i (by omega)]
    exact (highBound b 0 i (by omega)).symm
  intro e i _
  rw [watch h t i,e]

end Rule30.WriteChain.Select.Bank.Vote.Clock
