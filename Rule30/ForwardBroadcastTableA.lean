import Rule30.ForwardBroadcastPlans

namespace Rule30.ForwardBroadcast

/- Kernel checks for arrival classes 0 through 7. -/
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000

theorem verified0 : Verified 0 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified1 : Verified 1 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified2 : Verified 2 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified3 : Verified 3 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified4 : Verified 4 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified5 : Verified 5 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified6 : Verified 6 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified7 : Verified 7 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

end Rule30.ForwardBroadcast
