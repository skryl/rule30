import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeEastRead

/-!
Reading a genuine successor rules out all other numbers. Each competing turn would itself be decoded consistently if selected instead.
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

variable {M : Machine} {G i k n : Nat} {p q b c : Point} {z : Int}

theorem source (h : Room M G) (g : Growing M) (v : 2≤G)
    (r : Visit (Spine.rowAt M G i) G M.d k p)
    (s : Visit (Spine.rowAt M G i) G M.d (k+1) q)
    (a : knocks (Spine.rowAt M G i) G M.d p b)
    (d : knocks (Spine.rowAt M G i) G M.d q c)
    (u : seen (Spine.rowAt M G i) G M.d b z) (m : Nat) :
    seen (Spine.rowAt M G i) G M.d c (shiftBy G M.d z m) ↔
      m=iterateSource M.next i (k+1) := by
  have f : repeatable (Spine.rowAt M G i) M G i := Balanced.loadedRow ..
  obtain ⟨j,l,e⟩ := reached h g v f r
  have w := consecutive h g v f r s
  rw [(only h g v f s).mp d,(only h g v f r).mp a] at w
  rw [(only h g v f r).mp a] at e
  exact followsAt h l e w u m

theorem candidate (h : Room M G) (g : Growing M) (v : 2≤G)
    (r : Visit (Spine.rowAt M G i) G M.d k p)
    (a : knocks (Spine.rowAt M G i) G M.d p b)
    (w : q=Flow.Paths.join p (guide G M.d (iterateSource M.next i k) (M.d*n)))
    (d : knocks (Spine.rowAt M G i) G M.d q c)
    (u : seen (Spine.rowAt M G i) G M.d b z) (m : Nat) :
    seen (Spine.rowAt M G i) G M.d c (shiftBy G M.d z m) ↔ m=n := by
  have f : repeatable (Spine.rowAt M G i) M G i := Balanced.loadedRow ..
  obtain ⟨j,l,e⟩ := reached h g v f r
  rw [(only h g v f r).mp a] at e
  have y : repeatable (Flow.Relay.move (Spine.rowAt M G i) q) M G n := by
    rw [w,←Flow.Relay.joined]
    exact after h v (history h g v f r).1 _
  obtain ⟨t,s,y₁⟩ := d
  obtain ⟨n₁,t₁,rfl⟩ := clockTurn.mp s
  rw [(ready h y).mp t₁] at y₁
  apply followsAt h l e _ u m
  rw [←y₁,w,←(only h g v f r).mp a]
  exact rings v _ _ _ _

end East

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
