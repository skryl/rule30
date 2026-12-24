import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortFlashReader

/-!
One raw near bit at each selected split decides termination exactly.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Flash
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

variable {M : Machine} {i k : Nat} {x : Row} {p : Point}

theorem read (s : Small M) (g : Fast M) (f : ready x M i) (h : 0<i)
    (v : Visit x M.d k p) :
    let j := iterateSource M.next i k
    matchesAt x p (Trigger.card M j) ∧ (tap x p=false ↔ M.done j) ∧
      (∀ q,next x M.d p q ↔ ¬M.done j ∧ q=strike M.d i (M.next j)) := by
  obtain ⟨a,rfl⟩ := history s g f h v
  exact ⟨word f a,(reports f a).2,fun _ => turns s g f h a⟩

theorem event (s : Small M) (g : Fast M) (f : ready x M i) (h : 0<i) :
    seen x M.d ↔ Halts M.next M.done i := by
  constructor
  · rintro ⟨k,p,v,y⟩
    exact ⟨k,(read s g f h v).2.1.mp y⟩
  rintro ⟨k,y⟩
  have cover (t : Nat) : seen x M.d ∨ ∃p,Visit x M.d t p := by
    induction t with
    | zero => exact .inr ⟨_,.first ((first f).mpr rfl)⟩
    | succ t ih =>
      rcases ih with z|⟨p,v⟩
      · exact .inl z
      have a := read s g f h v
      by_cases z : M.done (iterateSource M.next i t)
      · exact .inl ⟨t,p,v,a.2.1.mpr z⟩
      exact .inr ⟨_,.more v ((a.2.2 _).mpr ⟨z,rfl⟩)⟩
  rcases cover k with z|⟨p,v⟩
  · exact z
  exact ⟨k,p,v,(read s g f h v).2.1.mpr y⟩

end Escort.Flash

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
