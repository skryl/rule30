import Rule30.CouplerStripeSelectBankVoteTriplePlan

/-! The following deep scan receives its three candidate
cells from the completed Toffoli. The controls are both inverted
for the next short visit. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Triple
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000
theorem backTable (c a b : Bool) :
    Select.evolve (call c a b) 2048=late c a b ∧
    Select.evolve (late c a b) 2048=slate c (!a) (!b) := by
  decide +revert +kernel

theorem back (c a b : Bool) : Select.evolve (call c a b) 4096=slate c (!a) (!b) := by
  have q := Select.add (call c a b) 2048 2048
  rw [(backTable c a b).1,(backTable c a b).2] at q
  exact q

end Rule30.WriteChain.Select.Bank.Vote.Triple
