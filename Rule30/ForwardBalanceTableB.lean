import Rule30.ForwardBalanceTableA

namespace Rule30.ForwardBalance

/- Independent kernel checks for gap classes 8 through 15. -/
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000

theorem checked8 : ∀ u, Works 8 u := by unfold Works; decide +kernel
theorem checked9 : ∀ u, Works 9 u := by unfold Works; decide +kernel
theorem checked10 : ∀ u, Works 10 u := by unfold Works; decide +kernel
theorem checked11 : ∀ u, Works 11 u := by unfold Works; decide +kernel
theorem checked12 : ∀ u, Works 12 u := by unfold Works; decide +kernel
theorem checked13 : ∀ u, Works 13 u := by unfold Works; decide +kernel
theorem checked14 : ∀ u, Works 14 u := by unfold Works; decide +kernel
theorem checked15 : ∀ u, Works 15 u := by unfold Works; decide +kernel

end Rule30.ForwardBalance
