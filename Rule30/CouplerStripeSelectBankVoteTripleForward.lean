import Rule30.CouplerStripeSelectBankVoteTriplePlan

/-! The physical preparation from an even return to the
next short visit, split into two kernel-checked 2048-step pieces. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Triple
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
theorem forwardTable (c a b : Bool) :
    Select.evolve (slate c a b) 2048=half c a b ∧
    Select.evolve (half c a b) 2048=call c a b := by
  decide +revert +kernel

theorem forward (c a b : Bool) : Select.evolve (slate c a b) 4096=call c a b := by
  have q := Select.add (slate c a b) 2048 2048
  rw [(forwardTable c a b).1,(forwardTable c a b).2] at q
  exact q

end Rule30.WriteChain.Select.Bank.Vote.Triple
