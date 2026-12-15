import Rule30.HiddenTileIvyLatch

/-! A stationary clock with exactly two changed comparisons
when the first marked launch arrives. One veto postpones both
by one whole turn. The clock keeps the new phase thereafter. -/
namespace Rule30.HiddenTile.Ivy.Alternate
open Willow (Slot older newer)
open Twig (Map Feed state Strike)

variable {r : Nat → Row} {x : Row} {k d j : Nat}

theorem comparison (a b t : Nat) :
    differs (cycle a) (cycle b) t ↔
      (t=24483 ∨ t=24517) ∧ ((a=0 ∧ 0<b) ∨ (b=0 ∧ 0<a)) := by
  have e (u : Nat) : older (cycle u)=decide (0<u) := by
    rw [Bool.eq_iff_iff,high,decide_eq_true_eq]
  have l (u : Nat) : (cycle u==0)=false := by
    unfold cycle
    split
    · rfl
    split <;> rfl
  rw [differs,l,l,e,e]
  simp only [ne_eq,not_true_eq_false,and_false,or_false,decide_eq_decide]
  omega

theorem phase (g : Clock r (fun u => cycle (u-k))) (t : Nat) :
    broken r t ↔ t=period*k+24483 ∨ t=period*k+24517 := by
  rw [g.broken,comparison]
  unfold period
  omega

theorem quiet (g : Ready x program 0) :
    (∀t,run x (t+period) 0=run x t 0) ∧ (∀u,¬occupied x u) ∧ (∀t,¬fires (run x) 0 t) := by
  have h (u : Nat) : ¬occupied x u := by
    rw [g.read,silent]
    decide
  refine ⟨?_,h,?_⟩
  · intro t
    apply Decidable.byContradiction
    change ¬broken (run x) t
    have e : Clock (run x) (state program 0 0) := g.clock
    rw [e.broken,silent,silent]
    simp [differs]
  intro t
  rw [g.fires]
  rintro ⟨k,_,u⟩
  exact h k u

theorem first (g : Ready x program 1) (t : Nat) :
    broken (run x) t ↔ t=24483 ∨ t=24517 := by
  have e : Clock (run x) (state program 0 1) := g.clock
  have q : state program 0 1=fun u => cycle (u-0) := funext (active 0)
  rw [q] at e
  exact phase e t

theorem postponed (g : Ready x program 1) (v : Strike d j) (t : Nat) :
    broken (veto x 1 d j) t ↔ t=period+24483 ∨ t=period+24517 := by
  have e : Clock (veto x 1 d j) (updated program 0 1 1) :=
    g.editedClock ((occupiedAt g 1).mpr (by decide)) v
  have q : updated program 0 1 1=fun u => cycle (u-1) := by
    funext u
    rw [revised _ _ _ (by decide),if_pos (show 1%2=1 by decide)]
    by_cases b : u<1
    · rw [if_pos b,show u=0 by omega]
    rw [if_neg b]
  rw [q] at e
  exact phase e t

end Rule30.HiddenTile.Ivy.Alternate
