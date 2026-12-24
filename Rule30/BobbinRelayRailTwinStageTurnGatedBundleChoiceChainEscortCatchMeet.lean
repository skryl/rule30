import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortCatchData

/-!
The two co-located returns have exactly one contact on a live input. That contact includes the pin and restores the whole invariant on every even result.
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

variable {M : Machine} {G i : Nat} {x : Row} {p : Point}

def next (M : Machine) (G i : Nat) := arrive G M.d i (M.next i)

theorem position (h : Room M G) (g : Growing M) (s : Halves M) (v : 2≤G)
    (f : repeatable x M G i) (u : 0<i) (l : ¬M.done i) :
    Data (shore x G) G M.d p ∧ Clock (shore x G) G M.d p ↔ p=next M G i := by
  have b := half g s l
  rw [dataPath h g s v f u l,clockPath h v f u]
  constructor
  · rintro ⟨⟨t,e⟩,⟨m,y⟩⟩
    have w := ((contact v M.pos).mp (e.trans y.symm)).2
    rw [←y,w,b.2]
    rfl
  rintro rfl
  have y : 0<M.d/2*M.next i := by omega
  refine ⟨⟨i-1,?_⟩,⟨M.d/2*M.next i-1,?_⟩⟩
  · exact (contact v M.pos).mpr ⟨by omega,b.2.symm⟩
  rw [Nat.sub_add_cancel y]
  rfl

theorem later (h : Room M G) (g : Growing M) (s : Halves M) (v : 2≤G)
    (f : repeatable x M G i) (u : 0<i) (l : ¬M.done i)
    (r : Data (shore x G) G M.d p) (q : Clock (shore x G) G M.d p) :
    0<p.1 ∧ Flow.Relay.move (shore x G) p 408=(M.next i%2 != 0) ∧
      (M.next i%2=0 → repeatable (Flow.Relay.move x p) M G (M.next i)) := by
  obtain rfl := (position h g s v f u l).mp ⟨r,q⟩
  refine ⟨?_,reports h g s v f _⟩
  have y := Nat.mul_pos (Nat.mul_pos (show 0<123360 by decide) (Balanced.positive h))
    (Nat.mul_pos (show 0<2*M.d by have := M.pos;omega) u)
  rw [next,arrive,guide,check,Spine.formula]
  dsimp only [Flow.Paths.join]
  omega

end Catch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
