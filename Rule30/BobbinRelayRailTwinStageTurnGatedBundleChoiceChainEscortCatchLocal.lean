import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortCatchAlarm

/-!
Each hop is inside the speed-one light cone, including both initial corrections and both re-entries to the meeting lane.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

namespace Catch
open Flow.Paths (join)

variable {G d a c z w : Nat}

theorem outbound (v : 2≤G) (l : 0<d) :
    localStep (inset G (dataStep G d)) ∧ localStep (dataStep G d) ∧
    localStep (inset G (clockStep G d)) ∧ localStep (clockStep G d) :=
  ⟨(extend v (show 0<1 by decide) _).2.1,(localOut G d).1,
    (extend v (show 0<2*d by omega) _).2.1,(localOut G d).2⟩

theorem returning (v : 2≤G) (l : 0<d) (a : Nat) :
    localStep (west G (beam G 1)) ∧ localStep (beam G 1) ∧
    localStep (west G (pointOf G d a 1)) ∧ localStep (pointOf G d a 1) :=
  ⟨(extend v (show 0<1 by decide) _).2.2,Balanced.localBeat ..,
    (extend v (show 0<Escort.span d a*1 by unfold Escort.span;omega) _).2.2,Balanced.localBeat ..⟩

theorem serial (v : 2≤G) (r : a<G) (u : 0<z) (b : z≤G) (y : w<G) (p : 0<c) :
    localStep (Balanced.wire G (some 1)) ∧
    Junction.link (Balanced.wire G (some a)) (Junction.reach G 1) ∧
    Junction.link (Junction.reach G z) (Junction.slot G z 1) ∧
    Junction.link (Junction.slot G z w) (beam G c) :=
  ⟨(Junction.toReach (show bounded G (some 1) from v) u b).1,
    (Spine.turns v r u b y p).2.1,(Spine.turns v r u b y p).2.2.1,
    Junction.toLaunch p u b y _⟩

end Catch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
