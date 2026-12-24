import Rule30.CouplerStripeQuartetSignalTable

/-! Kernel check of both input bits at every pair of six-bit snapshots. -/
namespace Rule30.WriteChain.Quartet.Signal
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000
set_option maxHeartbeats 8000000
theorem checked : cert.Known := by
  unfold Data.Known
  decide +kernel

end Rule30.WriteChain.Quartet.Signal
