import Rule30.ForwardLanesPlans

namespace Rule30.ForwardLanes

/- Kernel checks for arrival classes 0 through 3. -/
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000

theorem verified0 : Verified 0 := by
  constructor
  · unfold Writes Toggles
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified1 : Verified 1 := by
  constructor
  · unfold Writes Toggles
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified2 : Verified 2 := by
  constructor
  · unfold Writes Toggles
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified3 : Verified 3 := by
  constructor
  · unfold Writes Toggles
    decide +kernel
  · unfold Routes
    decide +kernel

end Rule30.ForwardLanes
