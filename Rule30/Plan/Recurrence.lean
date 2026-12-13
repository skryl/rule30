import Rule30.Plan.ShortAlarm
import Rule30.Front

/-!
An all-time classification for the neighboring pair 11 on arbitrary
bi-infinite rows. No periods or encoding assumptions are needed.
-/
namespace Rule30.Plan.Recurrence
open ShortAlarm Pinned

def FarPairs (x : Row) := ∀ r : Int, ∃ k < r, EqualPair x k
def Persists (x : Row) := ∀ t : Nat, ∃ j, run x t j = true
def Returns (x : Row) (i : Int) :=
  ∀ s : Nat, ∃ t ≥ s, run x t i = true ∧ run x t (i+1) = true

variable {x : Row} {i : Int}

theorem FarPairs.after (h : FarPairs x) (s : Nat) : FarPairs (run x s) := by
  intro r
  obtain ⟨k, near, pair⟩ := h (r-4*s)
  obtain ⟨m, _, hi, eq⟩ := advance pair s
  exact ⟨m, by omega, eq⟩

private theorem not_high (far : FarPairs x) (i : Int) : ¬ Held x i := by
  intro held
  obtain ⟨j, hi, pair⟩ := far i
  exact stripe (i-j).toNat (fun t _ => held t) j (by omega) hi pair

/-- If 11 never occurs, the right cell cannot become high, since
then it would stay high forever. The same holds one cell farther right. -/
private theorem visit (far : FarPairs x) (one : ∃ k, x k = true) (i : Int) :
    ∃ t : Nat, run x t i = true ∧ run x t (i+1) = true := by
  apply Classical.byContradiction
  intro miss
  have low (s : Nat) : run x s (i+1) = false := by
    cases h : run x s (i+1) with
    | false => rfl
    | true =>
      exfalso
      apply not_high (far.after s) (i+1)
      intro t
      induction t with
      | zero => exact h
      | succ t ih =>
        cases a : run (run x s) t i with
        | false => simp [run, step, localRule, a, ih]
        | true => exact False.elim (miss ⟨s+t, by rw [run_add]; exact ⟨a, ih⟩⟩)
  have next (s : Nat) : run x s (i+1+1) = false := by
    cases h : run x s (i+1+1) with
    | false => rfl
    | true =>
      exfalso
      apply not_high (far.after s) (i+1+1)
      intro t
      induction t with
      | zero => exact h
      | succ t ih =>
        have a : run (run x s) t (i+1) = false := by rw [← run_add, low]
        simp [run, step, localRule, a, ih]
  obtain ⟨k, hk⟩ := one
  have b := blank (k-(i+1)).natAbs (i := i+1) (fun t _ => ⟨low t, next t⟩) k
    (by omega) (by omega)
  exact Bool.false_ne_true (b.symm.trans hk)

private theorem pinned (h : ¬ FarPairs x) : ∃ k, Held x k := by
  obtain ⟨r, no⟩ := Classical.not_forall.mp h
  have flip (k : Int) (le : k ≤ r) : x (k-1) = !x k := by
    have ne : x (k-1) ≠ x k := fun eq => no ⟨k-1, by omega, by simpa [EqualPair] using eq⟩
    cases a : x (k-1) <;> cases b : x k <;> simp_all
  cases a : x r with
  | true => exact ⟨r, pin_of_alternating ⟨a,flip⟩⟩
  | false =>
    exact ⟨r-1, pin_of_alternating ⟨by rw [flip r (by omega),a]; rfl, fun j hj => flip j (by omega)⟩⟩

/-- Either 11 returns at every site, or it returns at none. The only
exceptions are an alternating left ray and eventual global extinction. -/
theorem returns_iff (x : Row) (i : Int) : Returns x i ↔ FarPairs x ∧ Persists x := by
  constructor
  · intro returns
    constructor
    · apply Classical.byContradiction
      intro h
      obtain ⟨k, held⟩ := pinned h
      let n := (i+1-k).toNat
      have ahead : i < k + 2*n := by unfold n; omega
      obtain ⟨t, late, first, second⟩ := returns (9*n)
      have pin : Held (run x t) (k+2*n) := by
        rw [← Nat.add_sub_of_le late, run_add]
        exact (spread held n).after _
      have eq : EqualPair (run x t) i := first.trans second.symm
      exact stripe (k+2*n-i).toNat (fun u _ => pin u) i (by omega) ahead eq
    · intro s
      apply Classical.byContradiction
      intro empty
      obtain ⟨t, late, first, _⟩ := returns s
      rw [← Nat.add_sub_of_le late, run_add, fixed_zero empty] at first
      exact empty ⟨i, first⟩
  · rintro ⟨far, active⟩ s
    obtain ⟨t, h⟩ := visit (far.after s) (active s) i
    exact ⟨s+t, by omega, by rw [run_add]; exact h⟩

/-- In particular this applies to every nonempty finite seed on the
blank background, including the single black cell. -/
theorem finite_seed {a b : Int} (left : ∀ j < a, x j = false)
    (right : ∀ j > b, x j = false) (one : ∃ k, x k = true) (i : Int) : Returns x i := by
  apply (returns_iff x i).mpr
  constructor
  · intro r
    exact ⟨min r a - 2, by omega, (left _ (by omega)).trans (left _ (by omega)).symm⟩
  · let zero : Row := fun _ => false
    have ne : x ≠ zero := by
      obtain ⟨k, h⟩ := one
      intro eq
      have := congrFun eq k
      simp [zero, h] at this
    intro t
    apply Classical.byContradiction
    intro empty
    apply run_ne_of_bounded ne (r := b) right t
    rw [fixed_zero (x := zero) (by simp [zero])]
    funext j
    cases eq : run x t j with
    | false => rfl
    | true => exact False.elim (empty ⟨j, eq⟩)

end Rule30.Plan.Recurrence
