import Rule30.CouplerStripeQuartetSignalTable

/-! Kernel check of rows 76 through 94. -/
namespace Rule30.WriteChain.Quartet.Signal
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxHeartbeats 8000000
theorem check4 : cert.Rows 4 := by
  unfold Data.Rows
  decide +kernel

end Rule30.WriteChain.Quartet.Signal
