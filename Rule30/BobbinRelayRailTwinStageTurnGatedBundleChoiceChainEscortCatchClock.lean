import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortCatchOut

/-!
An independent clock probe starts on the pin and returns to the pin lane at its first stride after the turn.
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

variable {M : Machine} {G d i : Nat} {x : Row} {p q : Point}

def Clock (x : Row) (G d : Nat) (p : Point) :=
  ∃e, first x G (clockStep G d) e ∧
    Ray (Flow.Paths.join e (west G (beam G 1))) (beam G 1) p

theorem clockPath (h : Room M G) (v : 2≤G) (f : repeatable x M G i) (l : 0<i) :
    Clock (shore x G) G M.d p ↔ ∃m,guide G M.d i (m+1)=p := by
  have u {q : Point} (z : west G q=check G M.d i) :
      Ray (Flow.Paths.join q (west G (beam G 1))) (beam G 1) p ↔
      ∃m,guide G M.d i (m+1)=p := by
    rw [reverse,z]
    exact along (fun m => guide G M.d i (m+1)) rfl
      (fun m => (strides G M.d 0 0 i 0 (m+1)).2)
  constructor
  · rintro ⟨e,r,t⟩
    exact (u (clockTurn h v f l r)).mp t
  intro y
  obtain ⟨e,r,t⟩ := clockExists h v f l
  exact ⟨e,r,(u t).mpr y⟩

end Catch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
