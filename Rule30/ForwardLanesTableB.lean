import Rule30.ForwardLanesTableA

namespace Rule30.ForwardLanes

/- Kernel checks for arrival classes 4 through 7. -/
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000

theorem verified4 : Verified 4 := by
  constructor
  · unfold Writes Toggles
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified5 : Verified 5 := by
  constructor
  · unfold Writes Toggles
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified6 : Verified 6 := by
  constructor
  · unfold Writes Toggles
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified7 : Verified 7 := by
  constructor
  · unfold Writes Toggles
    decide +kernel
  · unfold Routes
    decide +kernel

end Rule30.ForwardLanes
