import Rule30.ForwardBroadcastTableB

namespace Rule30.ForwardBroadcast

/- Kernel checks for arrival classes 16 through 23. -/
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000

theorem verified16 : Verified 16 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified17 : Verified 17 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified18 : Verified 18 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified19 : Verified 19 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified20 : Verified 20 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified21 : Verified 21 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified22 : Verified 22 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified23 : Verified 23 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

end Rule30.ForwardBroadcast
