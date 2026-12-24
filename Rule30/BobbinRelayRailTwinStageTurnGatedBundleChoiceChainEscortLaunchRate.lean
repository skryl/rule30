import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortLaunchWindow

/-!
The actual physical fields determine the next command. Clock candidates themselves also include every sufficiently large register, so the partner remains essential.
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

namespace Launch

variable {M : Machine} {x : Row} {G i n : Nat}

theorem rival (h : Room M G) (g : Growing M) (v : 2≤G) (d : 2≤M.d)
    (f : Live x M G i) (l : x 408=false) (b : horizon G≤n) :
    let p := guide G M.d i n
    Clock x G M.d p ∧ Live (Flow.Relay.move x p) M G n ∧
      (tap x p=true ↔ M.done n) ∧ (Data x G M.d p ↔ n=M.next i) := by
  have u : 0<n := by unfold horizon at b;omega
  have c : Clock x G M.d (guide G M.d i n) := by
    refine (clockPath h v d f).mpr ⟨n-1,?_⟩
    rw [Nat.sub_add_cancel u]
  have a : Live (Flow.Relay.move x (guide G M.d i n)) M G n := ⟨b,effect v f _⟩
  refine ⟨c,a,?_,?_⟩
  · rw [Catch.raw]
    exact test h a
  constructor
  · intro r
    exact ((same v M.pos).mp ((position h g v d f l).mp ⟨r,c⟩)).2
  intro e
  subst n
  exact ((position h g v d f l).mpr rfl).1

theorem current (h : Room M G) (f : Live x M G i) (l : x 408=false) (g : Growing M) :
    ∃a : Fin G,∃z : Fin (G+1),∃w : Fin G,
      Fields x G a z w ∧ digit a z=i%M.d ∧
      a.val*(i/M.d)+term M.d w=M.next i := by
  have u : ¬M.done i := fun e => Bool.false_ne_true (l.symm.trans ((test h f).mpr e))
  have p := (Spine.active h g u).2
  obtain ⟨z,w⟩ := (h.2 i).2
  refine ⟨⟨_,p⟩,⟨Balanced.weight M i,by omega⟩,⟨_,w⟩,
    (decoded h f u).mpr ⟨rfl,rfl,rfl⟩,(split g u).1,?_⟩
  dsimp only
  rw [(split g u).2,value u]

end Launch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
