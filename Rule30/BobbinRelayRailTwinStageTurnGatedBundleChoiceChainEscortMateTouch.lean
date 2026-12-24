import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateTransport

/-!
Collision is only a local meeting of the two pulse trains. Both arms move forward and the next common event is strictly later.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Mate
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)
open Two.Ray (Table)
open Dwell (Supported)

variable {x : Row} {M : Machine} {j : Nat} {p q : Point}

theorem cancel (p q r : Point) :
    Flow.Paths.join p q=Flow.Paths.join p r ↔ q=r := by
  simp only [Flow.Paths.join,Prod.mk.injEq,Nat.add_left_cancel_iff,Prod.ext_iff]

theorem collision (f : Port (Flow.Relay.move x p) M j) (g : Supported M) (l : ¬M.done j)
    (q : Point) : touch x M.d (Flow.Paths.join p Dwell.pin) q ↔
      q=Flow.Paths.join (Flow.Paths.join p (meeting M j)) Dwell.pin := by
  rw [touch,absolute,absolute,Balanced.associating]
  constructor
  · rintro ⟨⟨u,a,y⟩,⟨v,b,w⟩⟩
    have e := (cancel p u v).mp (y.trans w.symm)
    subst v
    obtain ⟨k,_,z⟩ := (endpoints f g l false u).mp a
    rw [←z] at a b y
    have c := (rendezvous f g l _).mp ⟨a,b⟩
    rw [c] at y
    exact y.symm
  rintro rfl
  obtain ⟨a,b⟩ := (rendezvous f g l _).mpr rfl
  exact ⟨⟨_,a,rfl⟩,_,b,rfl⟩

theorem progress {d : Nat} {s : Bool} {a : State} (e : Emit x d s a q) :
    a.pos.1≤q.1 := by
  induction e with
  | now => exact Nat.le_refl _
  | @next b p z ih =>
    dsimp only [step,Flow.Paths.join] at ih
    omega

theorem later {d : Nat} (c : touch x d p q) : p.1<q.1 := by
  have z := progress c.1
  dsimp only [Flow.Paths.join,leave] at z
  omega

end Escort.Mate

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
