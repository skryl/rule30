import Rule30.WatchHeadCanalLaneAttack

/-! Replace the freshly written parent at tick 6930, before
the next deletion. The comparison is against the zero write. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 280000
set_option maxRecDepth 4000
set_option Elab.async false

def birthTrial : Nat := laneCheckpoint% receipt 0 241380 127627

theorem changeBirth : birthTrial=receipt ^^^ 2^127627 := by decide +kernel

laneCone outputBirth birthTrial 56880 59067 1024

theorem heldBirth :
    outputBirth%2^59056=target%2^59056 ∧ outputBirth >>> 59056=1208 := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
