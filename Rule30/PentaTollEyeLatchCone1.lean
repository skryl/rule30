import Rule30.PentaTollEyeLatchCone0

namespace Rule30.Penta.Toll.EyeLatch
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Slice
set_option maxHeartbeats 40000000
set_option exponentiation.threshold 290000
set_option maxRecDepth 9000
set_option Elab.async false

def start1 : Nat := latchInput% 26
theorem start1Eq : start1=wire 26 := by decide +kernel
laneCone launch1 start1 10205 257746 1024
laneCone panel1 launch1 58901 139944 1024
laneCone pick1 panel1 87 139770 1024
laneCone half1 pick1 344 139082 1024
laneCone leave1 half1 10205 118672 1024
laneCone edge1 leave1 58901 870 1024
laneCone gate1 edge1 87 696 1024
laneCone finish1 gate1 344 8 1024

/-- A separate run with only the first pickup inverted. -/
def edit1 : Nat := laneCheckpoint% pick1 0 139770 70101
theorem edit1Eq : edit1=(pick1 ^^^ (1 <<< 70101)) := by decide +kernel
laneCone changed1 edit1 344 139082 1024
laneCone other1 changed1 69537 8 1024


end Rule30.Penta.Toll.EyeLatch
