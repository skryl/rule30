import Rule30.CouplerStripeQuartetSignalTable

/-! Kernel check of rows 133 through 151. -/
namespace Rule30.WriteChain.Quartet.Signal
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxHeartbeats 8000000
theorem check7 : cert.Rows 7 := by
  unfold Data.Rows
  decide +kernel

end Rule30.WriteChain.Quartet.Signal
