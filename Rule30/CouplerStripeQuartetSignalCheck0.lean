import Rule30.CouplerStripeQuartetSignalTable

/-! Kernel check of rows 0 through 18. -/
namespace Rule30.WriteChain.Quartet.Signal
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxHeartbeats 8000000
theorem check0 : cert.Rows 0 := by
  unfold Data.Rows
  decide +kernel

end Rule30.WriteChain.Quartet.Signal
