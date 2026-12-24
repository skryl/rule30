import Rule30.CouplerStripeSelectBankVoteEastRulerSource

/-! Successive clock doublings specify strictly deeper
marker positions along the common source chain. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required
open Bridge (Before)

def index (p r : Point) := (Depth.slot p.slot-Bridge.marker r).toNat

variable {x : Row} {j i k : Nat} {p : Point} {q : Nat → Point}

theorem Levels.next (a : Levels x p q) (h : Seed x j) (i : Nat) :
    Bridge.marker (q (i+1))<Bridge.marker (q i) := by
  have v : Visit x (q (i+1)).tick (q (i+1)).slot (q (i+1)).side := a.visits _
  rw [a.times,twice,←a.times] at v
  exact earlier h (a.visits i) v

theorem Levels.far (a : Levels x p q) (h : Seed x j) (l : i<k) :
    Bridge.marker (q k)<Bridge.marker (q i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases u : i=k
    · rw [u]
      exact a.next h k
    exact Int.lt_trans (a.next h k) (ih (by omega))

theorem Levels.below (a : Levels x p q) (h : Seed x j) (i : Nat) :
    p.slot<(q i).slot := by
  by_cases e : i=0
  · rw [e]
    exact a.grows
  have := a.far h (show 0<i by omega)
  have := Bridge.atMarker (q 0)
  have := Bridge.atMarker (q i)
  have := a.grows
  omega

theorem Levels.place (a : Levels x p q) (h : Seed x j) (i : Nat) :
    Bridge.marker (q i)=Bridge.place p (index p (q i)) := by
  have := a.below h i
  have := Bridge.atMarker (q i)
  rw [Bridge.level,index,Depth.slot]
  omega

theorem Levels.ordered (a : Levels x p q) (h : Seed x j) (l : i<k) :
    index p (q i)<index p (q k) := by
  have v := a.far h l
  rw [a.place h i,a.place h k,Bridge.level,Bridge.level] at v
  omega

theorem Levels.width (a : Levels x p q) (h : Seed x j) (l : i≤k) :
    index p (q i)≤index p (q k) := by
  rcases Nat.eq_or_lt_of_le l with e|e
  · rw [e];exact Nat.le_refl _
  exact Nat.le_of_lt (a.ordered h e)

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler
