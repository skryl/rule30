import Rule30.BobbinRelayRailTwentyThreeParallelFieldLiftSeed

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
All 110 forbidden factors are closed under preimages. The forward test verifies temporal period twelve for each of 168 recurrent factors.
-/

namespace Field.Lift
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

namespace Proof

private theorem notAllowed8 : verify notAllowed 8 30=true := by decide +kernel
private theorem notAllowed38 : verify notAllowed 38 30=true := by decide +kernel
private theorem notAllowed68 : verify notAllowed 68 30=true := by decide +kernel
private theorem notAllowed98 : verify notAllowed 98 12=true := by decide +kernel

theorem allnotAllowed : verify notAllowed 0 110=true :=
  (together first (together notAllowed8 (together notAllowed38 (together notAllowed68 notAllowed98))))

private theorem impliesFront8 : verify impliesFront 8 40=true := by decide +kernel
private theorem impliesFront48 : verify impliesFront 48 40=true := by decide +kernel
private theorem impliesFront88 : verify impliesFront 88 40=true := by decide +kernel
private theorem impliesFront128 : verify impliesFront 128 40=true := by decide +kernel

theorem allimpliesFront : verify impliesFront 0 168=true :=
  (together early (together impliesFront8 (together impliesFront48 (together impliesFront88 impliesFront128))))

end Proof

end Field.Lift

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
