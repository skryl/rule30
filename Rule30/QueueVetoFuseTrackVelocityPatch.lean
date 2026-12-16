import Rule30.QueueVetoFuseTrackVelocityTail

/-! A periodic eastern tail or a moving clock has a stationary
ceiling on every western Flare half ever reached. The only exception
in the periodic case is the perfect Flare row itself. -/
namespace Rule30.QueueVeto.FuseTrack.Velocity
open Rotor.Front.Pair.Compass.Queue.Flare
open Splice (pack left right)
set_option maxRecDepth 8192
set_option Elab.async false
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)

def Perfect (x : Row) := ∃ q : Int,∀ i : Int,x i=bit (q+i)
def Bounded (x : Row) := ∃ B : Int,∀ t : Nat,∀ b p : Int,Base (run x t) b p → b≤B

variable {x : Row} {a b d m q p : Int} {P t : Nat}

theorem first (h : Base x a p) (f : ¬ Perfect x) :
    ∃ i,a≤i ∧ History.Spot x (p-a) i := by
  have v : History.Field x (p-a) a := by
    intro i l
    rw [h i l];congr 1;omega
  apply Classical.byContradiction
  intro u
  apply f
  refine ⟨p-a,?_⟩
  intro i
  rcases History.locate v (i+1-a).toNat with e|e
  · exact e _ (by omega)
  exact (u e).elim

theorem Bound.fromBase (g : Bound x m) (h : Base x a q) (f : ¬ Perfect x)
    (u : Base (run x t) b p) : b≤m+↑(delay m a)+165 := by
  obtain ⟨i,l,e⟩ := first h f
  have z := g.ceiling e u
  unfold delay at *
  omega

theorem Bound.bounded (g : Bound x m) (f : ¬ Perfect x) : Bounded x := by
  by_cases e : ∃ a p,Base x a p
  · obtain ⟨a,p,h⟩ := e
    exact ⟨_,fun _ _ _ u => g.fromBase h f u⟩
  exact ⟨0,fun _ _ _ u => (e ⟨_,_,Back.past u⟩).elim⟩

theorem Bounded.notPerfect (h : Bounded x) : ¬Perfect x := by
  obtain ⟨B,h⟩ := h
  rintro ⟨q,g⟩
  have w : Base (run x 0) (B+1) (q+(B+1)) := by
    intro i _
    rw [run,g];congr 1;omega
  have v := h _ _ _ w
  omega

/-- Equivalence for any finite patch on a periodic eastern tail.
No assumptions on the west are needed for the equivalence. -/
theorem Eastern.iff (e : Eastern x d P) : Bounded x ↔ ¬ Perfect x :=
  ⟨Bounded.notPerfect,e.bound.bounded⟩

theorem clockNotPerfect (c : Clock) : ¬Perfect c.x := by
  rintro ⟨q,g⟩
  have w : Base (run c.x 0) (limit c+1) (q+(limit c+1)) := by
    intro i _
    rw [run,g];congr 1;omega
  have v := cap c w
  omega

theorem clockFirst (c : Clock) (f : Base c.x a p) :
    ∃ i,a≤i ∧ History.Spot c.x (p-a) i :=
  first f (clockNotPerfect c)

/-- A known initial Flare extent suffices in the explicit clock bound.
There is no need to compute the first disagreement. -/
theorem clockCeiling (c : Clock) (h : Base c.x a q) (u : Base (run c.x t) b p) :
    b≤limit c+↑(startup c a)+165 :=
  (clockBound c).fromBase h (clockNotPerfect c) u

theorem clockBounded (c : Clock) : Bounded c.x :=
  (clockBound c).bounded (clockNotPerfect c)

end Rule30.QueueVeto.FuseTrack.Velocity
