import Rule30.TransitFew

/-!
The capacity bound gives an exponential gap. Already at length m
one code is lost. At a length which is a multiple of m the losses
multiply.
-/
namespace Rule30.Transit.Capacity

theorem budget_mono (m n : Nat) {a b : Nat} (h : a ≤ b) :
    budget m n a ≤ budget m n b := by
  induction n generalizing a b with
  | zero =>
    cases a <;> cases b <;> first | exact Nat.le_refl _ | exact Nat.zero_le _ | omega
  | succ n ih =>
    cases a with
    | zero => exact Nat.zero_le _
    | succ a =>
      cases b with
      | zero => omega
      | succ b =>
        rw [budget,budget]
        exact Nat.add_le_add_left (ih (by omega)) _

theorem budget_mul (m n t r : Nat) (h : r ≤ m) :
    budget m (n+t) r ≤ budget m t r * cap m n := by
  induction t generalizing r with
  | zero =>
    cases r with
    | zero => simp [budget]
    | succ r =>
      rw [show budget m 0 (r+1) = 1 from rfl,Nat.one_mul]
      exact budget_mono m n h
  | succ t ih =>
    cases r with
    | zero => simp [budget]
    | succ r =>
      rw [← Nat.add_assoc,budget,budget,Nat.add_mul]
      exact Nat.add_le_add (ih _ (Nat.le_refl _)) (ih _ (by omega))

theorem cap_mul (m n t : Nat) : cap m (n+t) ≤ cap m t * cap m n :=
  budget_mul _ _ _ _ (Nat.le_refl _)

theorem cap_gap (m k : Nat) : cap m (m*k) ≤ (2^m-1)^k := by
  induction k with
  | zero =>
    rw [Nat.mul_zero,Nat.pow_zero]
    unfold cap
    cases m <;> simp [budget]
  | succ k ih =>
    rw [Nat.mul_succ]
    have eq : cap m m = 2^m-1 := by have := first_loss m;omega
    apply Nat.le_trans (cap_mul _ _ _)
    rw [eq,Nat.pow_succ,Nat.mul_comm _ (2^m-1)]
    exact Nat.mul_le_mul_left _ ih

theorem gap_physical
    (test : ∀ m, 0 < m → ∃ n b v, 2 < m*n ∧ Family (m*n) b v ∧
       b*(m*n)*(2^m-1)^n < 2^(m*n)) :
    Physical := by
  apply few_physical
  intro m
  cases m with
  | zero =>
    obtain ⟨n,b,v,lt,f,_⟩ := test 1 (by decide)
    refine ⟨1*n,b,v,lt,f,?_⟩
    simp only [cap,budget,Nat.mul_zero]
    exact Nat.pow_pos (by decide)
  | succ m =>
    obtain ⟨n,b,v,lt,f,p⟩ := test (m+1) (by omega)
    exact ⟨_,_,_,lt,f,Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (cap_gap _ _)) p⟩

end Rule30.Transit.Capacity
