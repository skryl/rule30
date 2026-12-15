import Rule30.HiddenTileIvyClock

/-! A state with the occupied-child bit set alternates forever
between 11 and 10. The unchanged second bit decides whether
losing the first leaves any path back to a marked launch. -/
namespace Rule30.HiddenTile.Ivy.Alternate
open Willow (Slot older newer)
open Twig (Map Feed state reset)

def step : Map := fun i => Willow.pair (older i || newer i) (older i ^^ newer i)
def program := constant step
def cycle (k : Nat) : Slot := if k=0 then 1 else if k%2=1 then 3 else 2

theorem silent (n k : Nat) : state program n 0 k=0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [state,ih];rfl

theorem active (n k : Nat) : state program n 1 k=cycle k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [state,ih,cycle,cycle,if_neg (show k+1≠0 by omega)]
    by_cases e : k=0
    · rw [if_pos e,if_pos (by omega)]
      rfl
    rw [if_neg e]
    by_cases b : k%2=1
    · rw [if_pos b,if_neg (by omega)]
      rfl
    rw [if_neg b,if_pos (by omega)]
    rfl

theorem high (k : Nat) : older (cycle k)=true ↔ 0<k := by
  by_cases h : k=0
  · subst k;decide
  rw [cycle,if_neg h]
  split <;> exact iff_of_true (by decide) (by omega)

theorem low (k : Nat) (a : 0<k) : newer (cycle k)=decide (k%2=1) := by
  rw [cycle,if_neg (by omega)]
  split
  · rw [decide_eq_true (by assumption)];rfl
  rw [decide_eq_false (by assumption)];rfl

theorem transition (n k : Nat) (a : 0<k) :
    reset program n 1 k=if k%2=1 then 3 else 0 := by
  rw [reset,active,low _ a]
  split
  · rw [decide_eq_true (by assumption)]; rfl
  rw [decide_eq_false (by assumption)]; rfl

theorem third (n k : Nat) : state program n 3 k=cycle (1+k) := by
  have l := active n (1+k)
  rw [state.add,active n 1] at l
  change state program (n+1) 3 k=cycle (1+k) at l
  have h : ∀q,state program q 3 k=state program 0 3 k := by
    clear l
    intro q
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [state,state,ih]
      rfl
  exact (h n).trans ((h (n+1)).symm.trans l)

theorem revised (n k u : Nat) (a : 0<k) :
    updated program n 1 k u=
      if u<k then cycle u else if k%2=1 then cycle (u-k) else 0 := by
  rcases Nat.lt_trichotomy u k with e|rfl|e
  · rw [updated,if_pos e,if_pos e,active]
  · rw [updated,if_neg (show ¬u<u by omega),if_pos rfl,if_neg (show ¬u<u by omega),active,
      low _ a,Nat.sub_self]
    split
    · rw [decide_eq_true (by assumption)];rfl
    rw [decide_eq_false (by assumption)];rfl
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (show k+1≤u by omega)
  rw [updated.after,transition _ _ a,if_neg (show ¬k+1+r<k by omega)]
  split
  · rw [third,show k+1+r-k=1+r by omega]
  rw [silent]

end Rule30.HiddenTile.Ivy.Alternate
