import Rule30.ForwardLanesTableF

namespace Rule30.ForwardLanes

/- Kernel checks for arrival classes 24 through 27. -/
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000

theorem verified24 : Verified 24 := by
  constructor
  · unfold Writes Toggles
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified25 : Verified 25 := by
  constructor
  · unfold Writes Toggles
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified26 : Verified 26 := by
  constructor
  · unfold Writes Toggles
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified27 : Verified 27 := by
  constructor
  · unfold Writes Toggles
    decide +kernel
  · unfold Routes
    decide +kernel

end Rule30.ForwardLanes
