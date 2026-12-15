import Rule30.TwoColumnRegionCost

/-!
A rank can stay the same or decrease on each transition. Run with
all other ranks replaced by HALT to delimit the current segment.
Its terminal state is exactly the next segment's initial state.
-/
namespace Rule30.Two.Column.Path.Region
open Reach
open Ray (Table Label State)
open Route (swapped exchange)
variable {m : Nat} {p : Table m} {s : State m} {b h i t n : Nat}

abbrev Rank (m : Nat) := Label m → Nat

def restrict (p : Table m) (r : Rank m) (n : Nat) : Table m := fun q =>
  if r q=n then p q else .halt

def ordered (p : Table m) (r : Rank m) :=
  ∀ s, r (step p s).pc≤r s.pc

structure Plan (p : Table m) (r : Rank m) : Prop where
  order : ordered p r
  region : ∀ q, simple (restrict p r (r q))

variable {r : Rank m}

theorem inside (g : r s.pc=n) : step (restrict p r n) s=step p s := by
  simp [step,restrict,g]

theorem lower (o : ordered p r) (h : Nat) : r (stateAt p s h).pc≤r s.pc := by
  induction h with
  | zero => exact Nat.le_refl _
  | succ h ih =>
    rw [Height.last]
    exact Nat.le_trans (o _) ih

theorem left (e : ¬stopped (restrict p r n) s) : r s.pc=n := by
  by_cases w : r s.pc=n
  · exact w
  exact False.elim (e (by simp [stopped,restrict,w]))

theorem equal (w : ∀ i, i<t → ¬stopped (restrict p r n) (stateAt (restrict p r n) s i)) :
    stateAt (restrict p r n) s t=stateAt p s t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Height.last,Height.last p,inside (left (w t (by omega))),ih (fun _ l => w _ (by omega))]

theorem first (a : First.atStep p s h) (r : Rank m) (n : Nat) :
    ∃ t, t≤h ∧ First.atStep (restrict p r n) s t := by
  apply (First.early _ _ _).mpr
  by_cases f : ∃ t, t<h ∧ stopped (restrict p r n) (stateAt (restrict p r n) s t)
  · obtain ⟨t,e,g⟩ := f
    exact ⟨t,Nat.le_of_lt e,g⟩
  refine ⟨h,Nat.le_refl _,?_⟩
  have w := equal (p:=p) (s:=s) (n:=n) (r:=r) (t:=h) (fun i l g => f ⟨i,l,g⟩)
  change stopped _ (stateAt _ _ _)
  rw [w,stopped,restrict]
  split
  · exact a.1
  rfl

theorem shift (o : ordered p r) (a : First.atStep p s h)
    (w : First.atStep (restrict p r (r s.pc)) s t) (v : t<h) :
    r (stateAt p s t).pc<r s.pc := by
  have e : stopped (restrict p r (r s.pc)) (stateAt (restrict p r (r s.pc)) s t) := w.1
  rw [equal w.2,stopped,restrict] at e
  split at e
  · exact False.elim (a.2 t v e)
  have := lower (s:=s) o t
  omega

theorem pass (o : Plan p r) (a : First.atStep p s h) (v : covers s b) :
    ∃ t, t≤h ∧ t<Transfer.cutoff m b ∧ covers (stateAt p s t) (capacity m b) ∧
      (t<h → r (stateAt p s t).pc<r s.pc) := by
  obtain ⟨t,e,w⟩ := first a r (r s.pc)
  obtain ⟨x,y⟩ := estimate w v (o.region s.pc)
  rw [equal w.2] at y
  exact ⟨t,e,x,y,shift o.order a w⟩

end Rule30.Two.Column.Path.Region
