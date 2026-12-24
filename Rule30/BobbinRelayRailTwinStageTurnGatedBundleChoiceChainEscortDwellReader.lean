import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortDwellCourse

/-!
Only two input-dependent actions remain. The first split decides termination and one high selects the next departure.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Dwell
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

variable {M : Machine} {d i j k : Nat} {x : Row} {p q : Point}

def next (x : Row) (d : Nat) (p q : Point) :=
  tap x p=true ∧ ∃u h v,listen x d p u h ∧ back u v ∧ scan x v h q

inductive Visit (x : Row) (d : Nat) : Nat → Point → Prop
  | first {p} : initial x d p → Visit x d 0 p
  | more {k p q} : Visit x d k p → next x d p q → Visit x d (k+1) q

def seen (x : Row) (d : Nat) := ∃ k p,Visit x d k p ∧ tap x p=false

theorem turns (s : Supported M) (f : ready x M i) (a : 0<i) (l : i≤j) :
    next x M.d (strike M.d i j) q ↔ ¬M.done j ∧ q=strike M.d i (M.next j) := by
  have b (v : Point) := returns (q:=v) M.pos l (Nat.lt_of_lt_of_le a l) (delay M j)
  have t : tap x (strike M.d i j)=true ↔ ¬M.done j := by
    rw [←(reports f j).2];cases tap _ _ <;> decide
  constructor
  · rintro ⟨y,u,h,v,z,p,g⟩
    have r := t.mp y
    obtain ⟨rfl,rfl⟩ := (find s f r).mp z
    rw [(b v).mp p] at g
    exact ⟨r,(contact f s l r).mp g⟩
  rintro ⟨v,rfl⟩
  exact ⟨t.mpr v,_,_,_,(find s f v).mpr ⟨rfl,rfl⟩,(b _).mpr rfl,(contact f s l v).mpr rfl⟩

theorem history (s : Supported M) (f : ready x M i) (h : 0<i)
    (v : Visit x M.d k p) :
    let j := iterateSource M.next i k
    i≤j ∧ p=strike M.d i j := by
  induction v with
  | first t => exact ⟨Nat.le_refl _,(first f).mp t⟩
  | more a t ih =>
    dsimp only
    rw [Spine.extend]
    obtain ⟨u,rfl⟩ := ih
    obtain ⟨y,z⟩ := (turns s f h u).mp t
    exact ⟨Nat.le_trans u (Nat.le_of_lt (Flash.grows s.1 y)),z⟩

theorem unique (s : Supported M) (f : ready x M i) (h : 0<i)
    (v : Visit x M.d k p) (w : Visit x M.d k q) : p=q :=
  (history s f h v).2.trans (history s f h w).2.symm

end Escort.Dwell

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
