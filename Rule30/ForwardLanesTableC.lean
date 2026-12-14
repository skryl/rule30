import Rule30.ForwardLanesTableB

namespace Rule30.ForwardLanes

/- Kernel checks for arrival classes 8 through 11. -/
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000

theorem verified8 : Verified 8 := by
  constructor
  · unfold Writes Toggles
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified9 : Verified 9 := by
  constructor
  · unfold Writes Toggles
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified10 : Verified 10 := by
  constructor
  · unfold Writes Toggles
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified11 : Verified 11 := by
  constructor
  · unfold Writes Toggles
    decide +kernel
  · unfold Routes
    decide +kernel

end Rule30.ForwardLanes
