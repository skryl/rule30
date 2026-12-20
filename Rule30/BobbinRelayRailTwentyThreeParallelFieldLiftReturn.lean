import Rule30.BobbinRelayRailTwentyThreeParallelFieldLiftSeed

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
Every candidate immediately before a backward window either extends the invariant, decreases a finite rank or contradicts a forbidden factor.
-/

namespace Field.Lift
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

namespace Proof

private theorem impliesBack8 : verify impliesBack 8 20=true := by decide +kernel
private theorem impliesBack28 : verify impliesBack 28 20=true := by decide +kernel
private theorem impliesBack48 : verify impliesBack 48 20=true := by decide +kernel
private theorem impliesBack68 : verify impliesBack 68 20=true := by decide +kernel
private theorem impliesBack88 : verify impliesBack 88 20=true := by decide +kernel
private theorem impliesBack108 : verify impliesBack 108 20=true := by decide +kernel
private theorem impliesBack128 : verify impliesBack 128 20=true := by decide +kernel
private theorem impliesBack148 : verify impliesBack 148 20=true := by decide +kernel
private theorem impliesBack168 : verify impliesBack 168 20=true := by decide +kernel
private theorem impliesBack188 : verify impliesBack 188 20=true := by decide +kernel
private theorem impliesBack208 : verify impliesBack 208 20=true := by decide +kernel
private theorem impliesBack228 : verify impliesBack 228 20=true := by decide +kernel
private theorem impliesBack248 : verify impliesBack 248 20=true := by decide +kernel
private theorem impliesBack268 : verify impliesBack 268 20=true := by decide +kernel
private theorem impliesBack288 : verify impliesBack 288 20=true := by decide +kernel
private theorem impliesBack308 : verify impliesBack 308 20=true := by decide +kernel
private theorem impliesBack328 : verify impliesBack 328 20=true := by decide +kernel
private theorem impliesBack348 : verify impliesBack 348 8=true := by decide +kernel

theorem allimpliesBack : verify impliesBack 0 356=true :=
  (together pilot (together impliesBack8 (together impliesBack28 (together impliesBack48 (together impliesBack68 (together impliesBack88 (together impliesBack108 (together impliesBack128 (together impliesBack148 (together impliesBack168 (together impliesBack188 (together impliesBack208 (together impliesBack228 (together impliesBack248 (together impliesBack268 (together impliesBack288 (together impliesBack308 (together impliesBack328 impliesBack348))))))))))))))))))

end Proof

end Field.Lift

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
