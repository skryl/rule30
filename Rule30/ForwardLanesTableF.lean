import Rule30.ForwardLanesTableE

namespace Rule30.ForwardLanes

/- Kernel checks for arrival classes 20 through 23. -/
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000

theorem verified20 : Verified 20 := by
  constructor
  · unfold Writes Toggles
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified21 : Verified 21 := by
  constructor
  · unfold Writes Toggles
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified22 : Verified 22 := by
  constructor
  · unfold Writes Toggles
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified23 : Verified 23 := by
  constructor
  · unfold Writes Toggles
    decide +kernel
  · unfold Routes
    decide +kernel

end Rule30.ForwardLanes
