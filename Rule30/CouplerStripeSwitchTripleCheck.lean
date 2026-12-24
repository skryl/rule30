import Rule30.CouplerStripeSwitchTripleField

/-! Kernel evaluation of the finite field for all input assignments. -/
namespace Rule30.WriteChain.Switch.Triple
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxHeartbeats 5000000
theorem trueCases (m : Input) : checks m=true := by
  cases m
  decide +revert +kernel

end Rule30.WriteChain.Switch.Triple
