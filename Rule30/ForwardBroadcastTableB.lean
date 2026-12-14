import Rule30.ForwardBroadcastTableA

namespace Rule30.ForwardBroadcast

/- Kernel checks for arrival classes 8 through 15. -/
set_option maxHeartbeats 90000000
set_option maxRecDepth 30000

theorem verified8 : Verified 8 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified9 : Verified 9 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified10 : Verified 10 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified11 : Verified 11 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified12 : Verified 12 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified13 : Verified 13 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified14 : Verified 14 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

theorem verified15 : Verified 15 := by
  constructor
  · unfold Writes
    decide +kernel
  · unfold Routes
    decide +kernel

end Rule30.ForwardBroadcast
