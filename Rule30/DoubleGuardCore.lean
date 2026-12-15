import Rule30.DoubleBase

/-!
The update on a finite right half-line commutes with discarding low bits.
It is injective, and each step needs just two more input bits than the
requested output prefix.
-/
namespace Rule30.Double

theorem H_shift (x k : Nat) : H x >>> k = H (x >>> k) := by
  simp only [H, Nat.shiftRight_xor_distrib, Nat.shiftRight_or_distrib,
    ← Nat.shiftRight_add, Nat.add_comm 1 k, Nat.add_comm 2 k]

theorem power_shift (n x k : Nat) : power n x >>> k = power n (x >>> k) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [power, power, ih, H_shift]

theorem power_plus (m n x : Nat) : power (m+n) x = power n (power m x) := by
  induction m generalizing x with
  | zero => simp [power]
  | succ m ih => rw [Nat.succ_add, power, power, ih]

theorem H_inj {x y : Nat} (h : H x = H y) : x=y := by
  induction m : x+y using Nat.strongRecOn generalizing x y with
  | ind m ih =>
    by_cases p : x+y=0
    · omega
    have e : x >>> 1=y >>> 1 := by
      refine ih ((x >>> 1) + (y >>> 1)) ?_ ?_ rfl
      · simp only [Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega
      · rw [← H_shift, ← H_shift, h]
    have f : x >>> 2=y >>> 2 := by
      rw [show (2:Nat)=1+1 by decide, Nat.shiftRight_add, Nat.shiftRight_add, e]
    unfold H at h
    rw [e, f] at h
    have hh := congrArg (fun z => z ^^^ ((y >>> 1) ||| (y >>> 2))) h
    simpa only [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero] using hh

theorem power_inj {n x y : Nat} (h : power n x = power n y) : x=y := by
  induction n generalizing x y with
  | zero => exact h
  | succ n ih => exact H_inj (ih h)

theorem low_of_more {x y m n : Nat} (le : m≤n) (h : x%2^n=y%2^n) :
    x%2^m=y%2^m := by
  rw [← Nat.mod_mod_of_dvd x (Nat.pow_dvd_pow 2 le), h,
    Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 le)]

theorem shift_low {x y m n k : Nat} (le : k+m≤n) (h : x%2^n=y%2^n) :
    (x >>> k)%2^m=(y >>> k)%2^m := by
  have e := low_of_more le h
  rw [Nat.pow_add] at e
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
    ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self y, e]

theorem H_low {x y m n : Nat} (le : m+2≤n) (h : x%2^n=y%2^n) :
    H x%2^m=H y%2^m := by
  simp only [H, Nat.xor_mod_two_pow, Nat.or_mod_two_pow]
  rw [low_of_more (show m≤n by omega) h, shift_low (show 1+m≤n by omega) h,
    shift_low (show 2+m≤n by omega) h]

theorem power_low {x y m n t : Nat} (le : m+2*t≤n) (h : x%2^n=y%2^n) :
    power t x%2^m=power t y%2^m := by
  induction t generalizing x y n with
  | zero => exact low_of_more (by omega) h
  | succ t ih =>
    rw [power, power]
    exact ih (n:=m+2*t) (by omega) (H_low (by omega) h)

end Rule30.Double
