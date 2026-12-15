import Rule30.TwoSixValveLearnPort

/-!
Arithmetic for a synchronous divider line. The low k digits
carry on the event immediately following an all-ones pattern.
A stale observation of digit k suffices on such an event.
-/
namespace Rule30.Two.Six.Valve.Learn.Parallel
open Arithmetic (Tape)

private theorem double (k n : Nat) (e : 2∣n+1) :
    (2^(k+1)∣n+1) ↔ (2^k∣n/2+1) := by
  rw [Nat.pow_succ]
  constructor
  · rintro ⟨r,t⟩
    refine ⟨r,?_⟩
    rw [Nat.mul_right_comm] at t
    omega
  rintro ⟨r,t⟩
  refine ⟨r,?_⟩
  rw [Nat.mul_right_comm]
  omega

private theorem misses (k n : Nat) (e : ¬2∣n+1) : ¬2^(k+1)∣n+1 := by
  rw [Nat.pow_succ]
  exact fun d => e (Nat.dvd_trans (Nat.dvd_mul_left _ _) d)

theorem half_adder (k n : Nat) :
    (n.testBit k ^^ decide (2^k∣n+1))=(n+1).testBit k ∧
    (n.testBit k && decide (2^k∣n+1))=decide (2^(k+1)∣n+1) := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.testBit_zero,Nat.pow_zero,Nat.pow_one,Nat.one_dvd,decide_true,
      Bool.xor_true,Bool.and_true]
    constructor <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega
  | succ k ih =>
    rw [Nat.testBit_succ,Nat.testBit_succ]
    by_cases e : 2∣n+1
    · simp only [show (n+1)/2=n/2+1 by omega,
        double k n e,double (k+1) n e]
      exact ih _
    simp only [show (n+1)/2=n/2 by omega,decide_eq_false (misses k n e),
      decide_eq_false (misses (k+1) n e),Bool.xor_false,Bool.and_false,and_self]

theorem lag (i : Nat) : 2*i-1<2^i := by
  cases i with
  | zero => decide
  | succ i =>
    induction i with
    | zero => decide
    | succ i ih => rw [Nat.pow_succ];omega

theorem stale {m n i : Nat} (l : m≤n) (e : n-m<2^i) (g : 2^i∣n+1) :
    m.testBit i=n.testBit i := by
  obtain ⟨r,h⟩ := g
  cases r with
  | zero => rw [Nat.mul_zero] at h;omega
  | succ r =>
    rw [Nat.mul_succ,Nat.mul_comm (2^i) r] at h
    have y (x : Nat) (b : m≤x) (a : x≤n) : x/2^i=r := by
      have u : r≤x/2^i := (Nat.le_div_iff_mul_le (Nat.two_pow_pos i)).mpr (by omega)
      have v : x/2^i<r+1 := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos i)).mpr (by
        rw [Nat.succ_mul];omega)
      omega
    have u := Nat.testBit_add m 0 i
    have v := Nat.testBit_add n 0 i
    rw [Nat.zero_add,y _ (Nat.le_refl _) l] at u
    rw [Nat.zero_add,y _ l (Nat.le_refl _)] at v
    exact u.trans v.symm

theorem growth (x : Tape) (m n : Nat) : count x n-count x m≤n-m := by
  by_cases l : m≤n
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
    induction d with
    | zero => simp
    | succ d ih =>
      rw [←Nat.add_assoc,count]
      have := ih (by omega)
      cases x (m+d) <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega
  have := count_mono x (show n≤m by omega)
  omega

/-- Digit zero is fresh. Each higher digit i is seen after a
round trip of 2*i−1 ticks. This exact test works for any event
sequence, including arbitrarily long gaps between events. -/
theorem lookback (x : Tape) (t k : Nat) :
    (∀ i, i<k → (count x (t-(2*i-1))).testBit i=true) ↔ 2^k∣count x t+1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have j (g : 2^k∣count x t+1) :
        (count x (t-(2*k-1))).testBit k=(count x t).testBit k := by
      have a := lag k
      have b := growth x (t-(2*k-1)) t
      exact stale (count_mono x (by omega)) (by omega) g
    have u := Bool.eq_iff_iff.mp (half_adder k (count x t)).2
    simp only [Bool.and_eq_true,decide_eq_true_eq] at u
    constructor
    · intro h
      have g := ih.mp (fun i l => h i (by omega))
      exact u.mp ⟨(j g).symm.trans (h k (by omega)),g⟩
    intro h i l
    obtain ⟨y,g⟩ := u.mpr h
    by_cases b : i=k
    · subst i; exact (j g).trans y
    exact ih.mpr g _ (by omega)

end Rule30.Two.Six.Valve.Learn.Parallel
