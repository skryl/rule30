import Rule30.WatchHeadCanalLaneGrowthZero

/-! Verify the edited low prefix at tick 63810. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Growth
open Slice

set_option maxHeartbeats 40000000
set_option exponentiation.threshold 280000
set_option maxRecDepth 4000
set_option Elab.async false

def oneInput : Nat := laneCheckpoint% Slice.initial 0 255240 127632

theorem oneFlip : oneInput=Slice.initial ^^^ 2^127632 := by decide +kernel

laneCone oneOutput oneInput 63810 50088 1024

theorem oneWord :
    oneOutput%2^50077=Slice.target%2^50077 ∧ oneOutput >>> 50077=1644 := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Growth
