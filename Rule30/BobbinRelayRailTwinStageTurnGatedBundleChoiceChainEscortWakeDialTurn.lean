import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeDialBank

/-!
A pair of clock turns isolates exactly one displacement per unit held at the later visit. The same timing guarantee applies to rival candidates.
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

variable {M : Machine} {x : Row} {G i k n : Nat} {p q b c : Point}

theorem dates (h : Room M G) (g : Growing M) (v : 2≤G)
    (f : repeatable x M G i) (r : Visit x G M.d k p) (s : Visit x G M.d (k+1) q)
    (u : knocks x G M.d p b) (w : knocks x G M.d q c) :
    c.1=b.1+spacing G M.d*iterateSource M.next i (k+1) := by
  have y := consecutive h g v f r s
  rw [(only h g v f r).mp u,(only h g v f s).mp w] at y
  rw [y,Flow.Paths.join,step]

theorem rivals (h : Room M G) (g : Growing M) (v : 2≤G)
    (f : repeatable x M G i) (r : Visit x G M.d k p)
    (u : knocks x G M.d p b)
    (y : q=Flow.Paths.join p (guide G M.d (iterateSource M.next i k) (M.d*n)))
    (w : knocks x G M.d q c) :
    c.1=b.1+spacing G M.d*n := by
  have e : repeatable (Flow.Relay.move x q) M G n := by
    rw [y,←Flow.Relay.joined]
    exact after h v (history h g v f r).1 _
  obtain ⟨t,d,a⟩ := w
  obtain ⟨j,t₁,rfl⟩ := clockTurn.mp d
  rw [(Escort.ready h e).mp t₁] at a
  have s : c=Flow.Paths.join b (axis G M.d 0 (3*n)) := by
    rw [←a,y,←(only h g v f r).mp u]
    exact rings v _ _ _ _
  rw [s,Flow.Paths.join,step]

end Dial

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
