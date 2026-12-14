import Rule30.ForwardBalanceTableB

namespace Rule30.ForwardBalance

/- Independent kernel checks for gap classes 16 through 23. -/
set_option maxRecDepth 30000
set_option maxHeartbeats 80000000

theorem checked16 : ∀ u, Works 16 u := by unfold Works; decide +kernel
theorem checked17 : ∀ u, Works 17 u := by unfold Works; decide +kernel
theorem checked18 : ∀ u, Works 18 u := by unfold Works; decide +kernel
theorem checked19 : ∀ u, Works 19 u := by unfold Works; decide +kernel
theorem checked20 : ∀ u, Works 20 u := by unfold Works; decide +kernel
theorem checked21 : ∀ u, Works 21 u := by unfold Works; decide +kernel
theorem checked22 : ∀ u, Works 22 u := by unfold Works; decide +kernel
theorem checked23 : ∀ u, Works 23 u := by unfold Works; decide +kernel

end Rule30.ForwardBalance
