import Rule30.CouplerStripeQuartetCarryTable

/-! Both next inputs are checked at every paired state. -/
namespace Rule30.WriteChain.Quartet
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxHeartbeats 4500000

theorem check0 : Checked depth false false := by
  unfold Checked
  decide +kernel

end Rule30.WriteChain.Quartet
