import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeDialRead

/-!
Fixed-interpreter specialization of the direct modular readout. The physical bit paths are selected once per input and the clock-turn instants come from Escort.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Wake
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

namespace Dial

open Rule30.DoubleRelay.Bobbin
open Spine (fixedWidth)

def pins (z r t : Nat) :=
  packet (bankAt Spine.program fixedWidth (Spine.entry z)) r t

variable {z k : Nat} {p q b c : Point}

theorem fixed (r : admitted z k p) (s : admitted z (k+1) q)
    (a : turnAt z p b) (d : turnAt z q c) (j m : Nat) :
    codebook Spine.program fixedWidth (Spine.entry z) j m (pins z j b.1) (pins z j c.1) ↔
      m%2^j=iterateSource Spine.program.next (Spine.entry z) (k+1)%2^j :=
  read (i:=Spine.entry z) (Spine.room Universal.program) (Spine.growing Universal.program)
    (Nat.le_add_left _ _) r s a d j m

theorem power (r : admitted z k p) (s : admitted z (k+1) q)
    (a : turnAt z p b) (d : turnAt z q c) (j : Nat) :
    pins z j c.1=pins z j b.1 ↔ 2^j ∣ iterateSource Spine.program.next (Spine.entry z) (k+1) :=
  direct (i:=Spine.entry z) (Spine.room Universal.program) (Spine.growing Universal.program)
    (Nat.le_add_left _ _) r s a d j

end Dial

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
