import Rule30.ForwardLanesTableD

namespace Rule30.ForwardLanes

/- Kernel checks for arrival classes 16 through 19. -/
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000

theorem verified16 : Verified 16 := by
  constructor
  · unfold Writes Toggles
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified17 : Verified 17 := by
  constructor
  · unfold Writes Toggles
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified18 : Verified 18 := by
  constructor
  · unfold Writes Toggles
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified19 : Verified 19 := by
  constructor
  · unfold Writes Toggles
    decide +kernel
  · unfold Routes
    decide +kernel

end Rule30.ForwardLanes
