import Rule30.CouplerStripeSelectBankVoteLayout

/-! The complete 2048-step return is checked by the
kernel on the packed 32-cell eastern suffix. -/
namespace Rule30.WriteChain.Select.Bank.Vote
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
open Switch.Register (right)
attribute [local irreducible] Switch.Register.right

theorem handoff (z p q r : Bool) :
    Select.evolve (word z p q r) 2048=word (west z q r) (high p q r) (low q r) r := by
  decide +revert +kernel

variable {x : Row} {z p q r : Bool}

theorem read (h : Loaded x z p q r) (u i : Nat) :
    right x u i=(Select.evolve (word z p q r) u).testBit i := by
  have a : Select.Match x 0 (word z p q r) (i+2*u+1) := by
    intro k _
    rw [Int.zero_add,h]
  simpa only [Int.zero_add] using Select.sound a u i (by omega)

theorem returnAt (h : Loaded x z p q r) :
    Loaded (right x 2048) (west z q r) (high p q r) (low q r) r := by
  intro i
  rw [read h,handoff]

end Rule30.WriteChain.Select.Bank.Vote
