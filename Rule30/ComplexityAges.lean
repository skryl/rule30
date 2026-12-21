/-!
Elapsed-time accounting for variable-duration operations, when the
time already accumulated is bounded in terms of each next duration.
-/
namespace Rule30.Complexity.Ages

variable {a : Nat → Nat} {n : Nat}

def Growth (a : Nat → Nat) (n : Nat) : Prop :=
  ∀i, i<n → 95*a i < 94*a (i+1)

theorem later (h : Growth a n) {i j : Nat} (l : i≤j) (b : j≤n) : a i ≤ a j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le l
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [Nat.add_succ,Nat.succ_eq_add_one (i+k)] at b ⊢
    have e := h (i+k) (by omega)
    have f := ih (by omega)
    omega

theorem accumulate (h : Growth a n) (i k : Nat) (b : i+k≤n) :
    94*a i+k*a i+k ≤ 94*a (i+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have start := later h (i:=i) (j:=i+k) (by omega) (by omega)
    have small := ih (by omega)
    have q := h (i+k) (by omega)
    rw [Nat.succ_mul k,Nat.add_succ i,Nat.succ_eq_add_one (i+k)]
    omega

theorem double (h : Growth a n) (i : Nat) (b : i+94≤n) :
    2*(a i+1) ≤ a (i+94)+1 := by
  have z := accumulate h i 94 b
  omega

theorem exponential (h : Growth a n) (k : Nat) (b : 94*k≤n) :
    2^k*(a 0+1) ≤ a n+1 := by
  have r : 2^k*(a 0+1) ≤ a (94*k)+1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ 94 k] at b ⊢
      rw [Nat.pow_succ,Nat.mul_comm (2^k),Nat.mul_assoc]
      exact Nat.le_trans (Nat.mul_le_mul_left 2 (ih (by omega))) (double h _ b)
  have e := later h b (Nat.le_refl _)
  omega

/-- Ten ticks of overhead suffice to absorb the additive slack. -/
theorem charge {age next duration : Nat}
    (bound : age < 94*duration+868) (cost : age+duration+10 ≤ next) :
    95*age < 94*next := by omega

end Rule30.Complexity.Ages
