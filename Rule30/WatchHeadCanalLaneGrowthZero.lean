import Rule30.WatchHeadCanalLaneEarly

/-! Verify the edited low prefix at tick 63810. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Growth
open Slice

set_option maxHeartbeats 40000000
set_option exponentiation.threshold 280000
set_option maxRecDepth 4000
set_option Elab.async false

def zeroInput : Nat := laneCheckpoint% Slice.headTrial 0 255240 127631

theorem zeroFlip : zeroInput=Slice.headTrial ^^^ 2^127631 := by decide +kernel

laneCone zeroOutput zeroInput 63810 50580 1024

theorem zeroWord :
    zeroOutput%2^50569=Slice.target%2^50569 ∧ zeroOutput >>> 50569=1959 := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Growth
