import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeEastSource

/-!
The same family of finite spatial tests for every input and all steps of the fixed interpreter. The starts are supplied by Escort, and the test size grows with the proposed address.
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

namespace East
open Rule30.TrackFront.Wake (Tile Key mass trim margin)

open Rule30.DoubleRelay.Bobbin
open Spine (fixedWidth entry)
variable {z k : Nat} {p q b c : Point} {w : Int}

theorem first (u : turnAt z (0,0) b) (m : Nat) :
    seen (Spine.installed z) fixedWidth Spine.program.d b (firstAt fixedWidth Spine.program.d m) ↔ m=entry z :=
  input (i:=entry z) (Spine.room Universal.program) (Spine.growing Universal.program)
    (by unfold Spine.budget;omega) u m

theorem fixed (r : admitted z k p) (s : admitted z (k+1) q)
    (a : turnAt z p b) (d : turnAt z q c)
    (u : seen (Spine.installed z) fixedWidth Spine.program.d b w) (m : Nat) :
    seen (Spine.installed z) fixedWidth Spine.program.d c
      (shiftBy fixedWidth Spine.program.d w m) ↔
      m=iterateSource Spine.program.next (entry z) (k+1) :=
  source (i:=entry z) (Spine.room Universal.program) (Spine.growing Universal.program)
    (by unfold Spine.budget;omega) r s a d u m

end East

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
