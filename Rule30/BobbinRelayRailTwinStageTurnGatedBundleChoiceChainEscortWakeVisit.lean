import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeSlices

/-!
The chosen windows begin at the unique clock lows of the actual two-probe route, including the last visit. Every position is still relative to the original row.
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

variable {M : Machine} {x : Row} {G i k n N : Nat} {p q : Point}

def start (M : Machine) (G i k : Nat) (p : Point) :=
  bell p G M.d (iterateSource M.next i k)

theorem valid (h : Room M G) (g : Growing M) (v : 2≤G) (f : repeatable x M G i)
    (r : Visit x G M.d k p) :
    let b := start M G i k p
    reachable b ∧ Active (Flow.Relay.move x b) M G 0 := by
  constructor
  · induction r with
    | first => exact firstBell h _
    | @next k p u t a b ih =>
      rw [start,Spine.extend,((position h g v (history h g v f t).1).mp ⟨a,b⟩).2,
        next,rings v]
      exact more h ih _
  dsimp only [start,bell]
  rw [checkPoint,←Flow.Relay.joined]
  exact present h (history h g v f r).1 _

def knocks (x : Row) (G d : Nat) (p b : Point) :=
  ∃t,Turn (Flow.Relay.move x p) (clockStep G d) t ∧ Flow.Paths.join p t=b

theorem only {b : Point} (h : Room M G) (g : Growing M) (v : 2≤G)
    (f : repeatable x M G i) (r : Visit x G M.d k p) :
    knocks x G M.d p b ↔ start M G i k p=b := by
  have t := (history h g v f r).1
  constructor
  · rintro ⟨u,y,z⟩
    obtain ⟨j,e,rfl⟩ := clockTurn.mp y
    subst_vars
    rw [(ready h t).mp e]
    rfl
  rintro rfl
  exact ⟨_,clockTurn.mpr ⟨_,(ready h t).mpr rfl,rfl⟩,rfl⟩

theorem consecutive (h : Room M G) (g : Growing M) (v : 2≤G)
    (f : repeatable x M G i) (r : Visit x G M.d k p) (s : Visit x G M.d (k+1) q) :
    start M G i (k+1) q=
      Flow.Paths.join (start M G i k p) (axis G M.d 0 (3*iterateSource M.next i (k+1))) := by
  cases s with
  | next t a b =>
    obtain rfl := unique h g v f r t
    rw [start,start,Spine.extend,((position h g v (history h g v f r).1).mp ⟨a,b⟩).2,
      next,rings v]

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
