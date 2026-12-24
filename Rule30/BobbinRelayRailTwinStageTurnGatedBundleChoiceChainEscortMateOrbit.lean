import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortMateTouch

/-!
The public reader uses the original spacetime alone, in absolute coordinates. Exactly at the common pulses, a high means halt and a low restarts the pair.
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

variable {M : Machine} {x : Row} {p q : Point} {i j k : Nat}

inductive Visit (x : Row) (d : Nat) : Nat → Point → Prop
  | first : Visit x d 0 Dwell.pin
  | next {k p q} : Visit x d k p → tap x p=false → touch x d p q → Visit x d (k+1) q

def event (x : Row) (d : Nat) := ∃k p,Visit x d k p ∧ tap x p=true

def Ready (x : Row) (M : Machine) (j : Nat) (p : Point) :=
  ∃u,p=Flow.Paths.join u Dwell.pin ∧ Port (Flow.Relay.move x u) M j

theorem alarm (a : Ready x M j p) : tap x p=true ↔ M.done j := by
  obtain ⟨u,rfl,f⟩ := a
  rw [←Balanced.absolute,status f]

theorem live (a : Ready x M j p) (g : Supported M) (t : tap x p=false) :
    ∃q,touch x M.d p q ∧ Ready x M (M.next j) q ∧
      ∀r,touch x M.d p r → r=q := by
  have l : ¬M.done j := by rw [←alarm a,t];decide
  obtain ⟨u,rfl,f⟩ := a
  refine ⟨_,(collision f g l _).mpr rfl,⟨_,rfl,?_⟩,fun _ => (collision f g l _).mp⟩
  rw [←Flow.Relay.joined]
  exact restored f g l

theorem invariant (f : Port x M i) (g : Supported M) (v : Visit x M.d k p) :
    k≤p.1 ∧ Ready x M (iterateSource M.next i k) p := by
  induction v with
  | first =>
    refine ⟨Nat.zero_le _,(0,0),rfl,?_⟩
    change Port (Flow.view _ 0 0) _ i
    rw [Flow.startView];exact f
  | @next n p q v a c ih =>
    obtain ⟨r,_,b,w⟩ := live ih.2 g a
    have := later c
    rw [Spine.extend]
    refine ⟨by omega,?_⟩
    rw [w q c];exact b

theorem exactEvent (f : Port x M i) (g : Supported M) :
    event x M.d ↔ Halts M.next M.done i := by
  constructor
  · rintro ⟨k,p,v,y⟩
    exact ⟨k,(alarm (invariant f g v).2).mp y⟩
  rintro ⟨k,y⟩
  have cover (n : Nat) : event x M.d ∨ ∃p,Visit x M.d n p := by
    induction n with
    | zero => exact .inr ⟨_,.first⟩
    | succ n ih =>
      rcases ih with e|⟨p,v⟩
      · exact .inl e
      cases h : tap x p with
      | false =>
        obtain ⟨q,a,_⟩ := live (invariant f g v).2 g h
        exact .inr ⟨q,.next v h a⟩
      | true => exact .inl ⟨n,p,v,h⟩
  rcases cover k with e|⟨p,v⟩
  · exact e
  exact ⟨k,p,v,(alarm (invariant f g v).2).mpr y⟩

end Escort.Mate

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
