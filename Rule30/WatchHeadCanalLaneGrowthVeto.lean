import Rule30.WatchHeadCanalLaneGrowthOne

/-! Verify the edited low prefix at tick 63810. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Growth
open Slice

set_option maxHeartbeats 40000000
set_option exponentiation.threshold 280000
set_option maxRecDepth 4000
set_option Elab.async false

def vetoInput : Nat := laneCheckpoint% Slice.receipt 0 241380 127632

theorem vetoFlip : vetoInput=Slice.receipt ^^^ 2^127632 := by decide +kernel

laneCone vetoOutput vetoInput 56880 58944 1024

theorem vetoWord :
    vetoOutput%2^58933=Slice.target%2^58933 ∧ vetoOutput >>> 58933=1366 := by decide +kernel

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Growth
