import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortBeaconReader

/-!
Every allowed schedule is correct for the original two-counter program, including immediate stops.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Beacon
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Dwell (Supported ready lane key delay frame hit strike atSlot span beta base charge tape cost frames place distance length origin initialFrame pin)

open Two.Ray (Table)
variable {m i k : Nat} {x : Row} {E : Point → Bool} {p q : Point} {u : Table m}

theorem signal (a : Allows (machine u).d E) (f : Dwell.ready x (machine u) i)
    (v : Valid m i) (g : 0<i) (w : Visit x (machine u).d E k p) :
    let j := iterateSource (machine u).next i k
    (tap x p=false ↔ (machine u).done j) ∧
      (∀ q,next x (machine u).d E p q ↔
        ¬(machine u).done j ∧ q=Dwell.strike (machine u).d i ((machine u).next j)) := by
  obtain ⟨z,t,rfl⟩ := history a f v g w
  exact ⟨(Dwell.reports f _).2,fun _ => step a f z (Nat.lt_of_lt_of_le g t) t⟩

theorem event (a : Allows (machine u).d E) (f : Dwell.ready x (machine u) i)
    (v : Valid m i) (g : 0<i) :
    seen x (machine u).d E ↔ Halts (machine u).next (machine u).done i := by
  constructor
  · rintro ⟨k,p,w,y⟩
    exact ⟨k,(signal a f v g w).1.mp y⟩
  rintro ⟨k,y⟩
  have cover (t : Nat) : seen x (machine u).d E ∨ ∃p,Visit x (machine u).d E t p := by
    induction t with
    | zero => exact .inr ⟨_,.first ((Dwell.first f).mpr rfl)⟩
    | succ t ih =>
      rcases ih with z|⟨p,w⟩
      · exact .inl z
      have x₁ := signal a f v g w
      by_cases z : (machine u).done (iterateSource (machine u).next i t)
      · exact .inl ⟨t,p,w,x₁.1.mpr z⟩
      exact .inr ⟨_,.more w ((x₁.2 _).mpr ⟨z,rfl⟩)⟩
  rcases cover k with z|⟨p,w⟩
  · exact z
  exact ⟨k,p,w,(signal a f v g w).1.mpr y⟩

theorem source (a : Allows (machine u).d E) (c : Two.Ray.State m) :
    seen (Dwell.source (machine u) (Spine.encode 13 (state c))) (machine u).d E ↔
      Halts (Two.step u) (Two.stopped u) c :=
  (event a (Dwell.prepared ..) (valid c) (Flash.positive _)).trans
    ((Spine.faithful (table u) _ (show Spine.clean 13 by unfold Spine.clean;decide)).trans
    (simulates u c))

end Escort.Beacon

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
