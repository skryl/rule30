import Rule30.WatchHeadCanalLaneNormal

/-! Change just the generated parent at its own command time.
Retain enough cells for the next intact western station and lock. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 280000
set_option maxRecDepth 4000
set_option Elab.async false

def parentTrial : Nat := laneCheckpoint% phase 0 240516 127627

theorem changeParent : parentTrial=phase ^^^ 2^127627 := by decide +kernel

laneCone outputParent parentTrial 56448 59518 1024

theorem heldParent :
    outputParent%2^59507=target%2^59507 ∧ outputParent >>> 59507=212 := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
