import Rule30.ForwardLanesTableC

namespace Rule30.ForwardLanes

/- Kernel checks for arrival classes 12 through 15. -/
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000

theorem verified12 : Verified 12 := by
  constructor
  · unfold Writes Toggles
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified13 : Verified 13 := by
  constructor
  · unfold Writes Toggles
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified14 : Verified 14 := by
  constructor
  · unfold Writes Toggles
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified15 : Verified 15 := by
  constructor
  · unfold Writes Toggles
    decide +kernel
  · unfold Routes
    decide +kernel

end Rule30.ForwardLanes
