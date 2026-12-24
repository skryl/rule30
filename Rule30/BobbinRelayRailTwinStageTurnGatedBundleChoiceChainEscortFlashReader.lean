import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortFlashScan

/-!
The reader alternates a bounded instruction word, a return to the external reference, and a first-split scan.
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

variable {M : Machine} {d i j k : Nat} {x : Row} {p q : Point}

/-- All command bits come from the previous collision. Between the
return and the next collision only the first-split test is used. -/
def next (x : Row) (d : Nat) (p q : Point) :=
  ∃r : Fin d,∃a b : Fin (Trigger.radix d),
    matchesAt x p (Trigger.address d r a b) ∧
    ∃u,back d p u ∧ scan x d r a b u q

inductive Visit (x : Row) (d : Nat) : Nat → Point → Prop
  | first {p} : initial x d p → Visit x d 0 p
  | more {k p q} : Visit x d k p → next x d p q → Visit x d (k+1) q

def seen (x : Row) (d : Nat) := ∃ k p,Visit x d k p ∧ tap x p=false

theorem turns (s : Small M) (g : Fast M) (f : ready x M i) (h : 0<i) (l : i≤j) :
    next x M.d (strike M.d i j) q ↔ ¬M.done j ∧ q=strike M.d i (M.next j) := by
  have t (u : Point) := returns (q:=u) M.pos l (Nat.lt_of_lt_of_le h l)
  constructor
  · rintro ⟨r,a,b,z,u,y,w⟩
    obtain ⟨l₁,l₂,l₃,l₄⟩ := (command f s l r.isLt a.isLt b.isLt).mp z
    rw [l₂,l₃,l₄,(t u).mp y] at w
    exact ⟨l₁,(contact f g l l₁).mp w⟩
  rintro ⟨v,rfl⟩
  have b := s.1 j
  have r := Nat.mod_lt j M.pos
  exact ⟨⟨_,r⟩,⟨_,b.1⟩,⟨_,b.2⟩,(command f s l r b.1 b.2).mpr ⟨v,rfl,rfl,rfl⟩,
    _,(returns M.pos l (Nat.lt_of_lt_of_le h l)).mpr rfl,(contact f g l v).mpr rfl⟩

theorem history (s : Small M) (g : Fast M) (f : ready x M i) (h : 0<i)
    (v : Visit x M.d k p) :
    let j := iterateSource M.next i k
    i≤j ∧ p=strike M.d i j := by
  induction v with
  | first t => exact ⟨Nat.le_refl _,(first f).mp t⟩
  | more a t ih =>
    dsimp only
    rw [Spine.extend]
    obtain ⟨u,rfl⟩ := ih
    obtain ⟨y,z⟩ := (turns s g f h u).mp t
    exact ⟨Nat.le_trans u (Nat.le_of_lt (grows g y)),z⟩

theorem unique (s : Small M) (g : Fast M) (f : ready x M i) (h : 0<i)
    (v : Visit x M.d k p) (w : Visit x M.d k q) : p=q :=
  (history s g f h v).2.trans (history s g f h w).2.symm

end Escort.Flash

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
