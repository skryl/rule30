import Rule30.BobbinRelayRailTwentyThreeParallelFieldPairTrioLogicStoreFlowAlignedRaw

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

/-!
The residual history exiting the 676 rays is exactly 38 ordinary Q pulses, including the final projector's reserve.
-/

namespace Field.Pair
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x s : Tape} {n i k t r : Nat} {b h : Bool} {p : Bits}

namespace Trio

variable {u v z : Trace} {w y : Tape → Tape} {m l j : Nat}

namespace Logic

variable {α : Type}

namespace Store

namespace Flow

namespace Aligned
open Field.Crystal

theorem restored : walk prior (post empty) 534=stack 9 := by
  decide +kernel

theorem stock (s : Tape) : load isZero s=raw (reserve 38 s) := by
  rw [flatten,restored,reserve,reserve,consecutive]
  rfl

end Aligned

end Flow

end Store

end Logic

end Trio

end Field.Pair

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
