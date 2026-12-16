import Rule30.PentaTollEyeLatchWord

namespace Rule30.Penta.Toll.EyeLatch
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 290000
set_option maxRecDepth 9000
set_option Elab.async false

def start0 : Nat := latchInput% 78
theorem start0Eq : start0=wire 78 := by decide +kernel
laneCone launch0 start0 10205 257746 1024
laneCone panel0 launch0 58901 139944 1024
laneCone pick0 panel0 87 139770 1024
laneCone half0 pick0 344 139082 1024
laneCone leave0 half0 10205 118672 1024
laneCone edge0 leave0 58901 870 1024
laneCone gate0 edge0 87 696 1024
laneCone finish0 gate0 344 8 1024

/-- A separate run with only the first pickup inverted. -/
def edit0 : Nat := laneCheckpoint% pick0 0 139770 70101
theorem edit0Eq : edit0=(pick0 ^^^ (1 <<< 70101)) := by decide +kernel
laneCone changed0 edit0 344 139082 1024
laneCone other0 changed0 69537 8 1024


end Rule30.Penta.Toll.EyeLatch
