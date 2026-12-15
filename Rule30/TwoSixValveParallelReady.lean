import Rule30.TwoSixValveParallelLine

/-!
The downward signal combines delayed digits. It need only be
correct when a full carry is possible on the next observation.
-/
namespace Rule30.Two.Six.Valve.Learn.Parallel
open Arithmetic (Tape)

theorem downward (x : Tape) (k t i : Nat) (l : i<k) :
    ready (line x k (t+1)) k i =
      ((count x (t+1-i)).testBit i && ready (line x k t) k (i+1)) := by
  rw [←(digits x k (t+1) i l).1]
  simp only [line,ready,if_pos l,step,gate]

theorem collects (x : Tape) (k t i : Nat) :
    ready (line x k t) k i=true ↔
      ∀ j, i≤j → j<k → (count x (t-(j-i)-j)).testBit j=true := by
  induction t generalizing i with
  | zero =>
    by_cases l : i<k
    · constructor
      · simp [line,ready,off,l]
      intro h
      have := h i (Nat.le_refl _) l
      simp [count] at this
    exact ⟨fun _ j a b => False.elim (l (by omega)),fun _ => by simp [ready,l]⟩
  | succ t ih =>
    by_cases l : i<k
    · rw [downward x k t i l,Bool.and_eq_true,ih]
      constructor
      · rintro ⟨u,v⟩ j a b
        by_cases e : j=i
        · subst j;simpa using u
        rw [show t+1-(j-i)-j=t-(j-(i+1))-j by omega]
        exact v j (by omega) b
      intro h
      refine ⟨by simpa using h i (Nat.le_refl _) l,?_⟩
      intro j a b
      rw [show t-(j-(i+1))-j=t+1-(j-i)-j by omega]
      exact h j (by omega) b
    exact ⟨fun _ j a b => False.elim (l (by omega)),fun _ => by simp [ready,l]⟩

theorem prepared (x : Tape) (k t : Nat) :
    (if k=0 then true else (line x k t 0).digit && ready (line x k t) k 1)=true ↔
      2^k∣count x t+1 := by
  by_cases z : k=0
  · simp [z]
  rw [if_neg z,←lookback,Bool.and_eq_true,(digits x k t 0 (by omega)).1,collects]
  constructor
  · rintro ⟨d,h⟩ i b
    by_cases p : i=0
    · subst i;simpa using d
    rw [show t-(2*i-1)=t-(i-1)-i by omega]
    exact h i (by omega) b
  intro h
  refine ⟨by simpa using h 0 (by omega),?_⟩
  intro j a b
  rw [show t-(j-1)-j=t-(2*j-1) by omega]
  exact h j b

/-- Per-event equivalence for arbitrary input streams. -/
theorem immediate (x : Tape) (k t : Nat) :
    answer k (line x k t) (x t)=(watch x k (t+1)).2 := by
  apply Bool.eq_iff_iff.mpr
  rw [answer,Bool.and_eq_true,prepared,fired,count]
  cases x t <;> simp

end Rule30.Two.Six.Valve.Learn.Parallel
