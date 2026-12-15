import Rule30.WatchHeadCanalLaneBirth

/-! Independently change the original head at tick zero. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 280000
set_option maxRecDepth 4000
set_option Elab.async false

def headTrial : Nat := laneCheckpoint% initial 0 255240 127637

theorem changeHead : headTrial=initial ^^^ 2^127637 := by decide +kernel

laneCone outputHead headTrial 63810 50580 1024

theorem heldHead :
    outputHead%2^50569=target%2^50569 ∧ outputHead >>> 50569=1959 := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
