import Rule30.PentaTollEyeLatchCone1

namespace Rule30.Penta.Toll.EyeLatch
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 290000
set_option maxRecDepth 9000
set_option Elab.async false

def start2 : Nat := latchInput% 238
theorem start2Eq : start2=wire 238 := by decide +kernel
laneCone launch2 start2 10205 257746 1024
laneCone panel2 launch2 58901 139944 1024
laneCone pick2 panel2 87 139770 1024
laneCone half2 pick2 344 139082 1024
laneCone leave2 half2 10205 118672 1024
laneCone edge2 leave2 58901 870 1024
laneCone gate2 edge2 87 696 1024
laneCone finish2 gate2 344 8 1024

/-- A separate run with only the first pickup inverted. -/
def edit2 : Nat := laneCheckpoint% pick2 0 139770 70101
theorem edit2Eq : edit2=(pick2 ^^^ (1 <<< 70101)) := by decide +kernel
laneCone changed2 edit2 344 139082 1024
laneCone other2 changed2 69537 8 1024


end Rule30.Penta.Toll.EyeLatch
