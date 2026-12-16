import Rule30.PentaTollEyeLatchCone2

namespace Rule30.Penta.Toll.EyeLatch
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 290000
set_option maxRecDepth 9000
set_option Elab.async false

def start3 : Nat := latchInput% 50
theorem start3Eq : start3=wire 50 := by decide +kernel
laneCone launch3 start3 10205 257746 1024
laneCone panel3 launch3 58901 139944 1024
laneCone pick3 panel3 87 139770 1024
laneCone half3 pick3 344 139082 1024
laneCone leave3 half3 10205 118672 1024
laneCone edge3 leave3 58901 870 1024
laneCone gate3 edge3 87 696 1024
laneCone finish3 gate3 344 8 1024

/-- A separate run with only the first pickup inverted. -/
def edit3 : Nat := laneCheckpoint% pick3 0 139770 70101
theorem edit3Eq : edit3=(pick3 ^^^ (1 <<< 70101)) := by decide +kernel
laneCone changed3 edit3 344 139082 1024
laneCone other3 changed3 69537 8 1024


end Rule30.Penta.Toll.EyeLatch
