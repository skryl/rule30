import Rule30.DoubleRelayBobbinUniversal

/-! Recovering the six exponents requires only repeated exact division.
Four of them suffice at the common entry to the interpreter. -/
namespace Rule30.DoubleRelay.Bobbin.Universal
set_option Elab.async false

def exponent (a n : Nat) : Nat :=
  if h : 0<n ∧ 1<a ∧ n%a=0 then exponent a (n/a)+1 else 0
termination_by n
decreasing_by exact Nat.div_lt_self h.1 h.2.1

theorem exponent_mul {a n : Nat} (h : 1<a) (l : 0<n) :
    exponent a (a*n) = exponent a n + 1 := by
  have q : 0<a := by omega
  rw [exponent,dif_pos ⟨Nat.mul_pos q l,h,by simp⟩,Nat.mul_div_cancel_left _ q]

theorem exponent_zero {a n : Nat} (h : n%a≠0) : exponent a n = 0 := by
  rw [exponent,dif_neg (fun e => h e.2.2)]

theorem positive (p x y i s t : Nat) : 0<pack p x y i s t := by
  unfold pack
  repeat' first | apply Nat.mul_pos | apply Nat.pow_pos | decide

theorem programDigit (p x y i s t : Nat) : exponent 7 (pack p x y i s t) = p := by
  induction p with
  | zero => exact exponent_zero (by simp [testP])
  | succ p ih => rw [P,exponent_mul (by decide) (positive _ _ _ _ _ _),ih]

theorem xDigit (p x y i s t : Nat) : exponent 11 (pack p x y i s t) = x := by
  induction x with
  | zero => exact exponent_zero (by simp [testX])
  | succ x ih => rw [X,exponent_mul (by decide) (positive _ _ _ _ _ _),ih]

theorem yDigit (p x y i s t : Nat) : exponent 13 (pack p x y i s t) = y := by
  induction y with
  | zero => exact exponent_zero (by simp [testY])
  | succ y ih => rw [Y,exponent_mul (by decide) (positive _ _ _ _ _ _),ih]

theorem indexDigit (p x y i s t : Nat) : exponent 2 (pack p x y i s t) = i := by
  induction i with
  | zero => exact exponent_zero (by simp [testI])
  | succ i ih => rw [I,exponent_mul (by decide) (positive _ _ _ _ _ _),ih]

def unfield (u : Nat) : Nat × Nat :=
  let d := exponent 2 u
  (d,u / 2^d / 2)

theorem fieldPower (n t : Nat) : field n t = 2^n * (2*t+1) := by
  induction n with
  | zero => simp [field]
  | succ n ih => rw [field,ih,Nat.pow_succ',Nat.mul_assoc]

theorem fieldDigit (n t : Nat) : exponent 2 (field n t) = n := by
  induction n with
  | zero => exact exponent_zero (by rw [field];omega)
  | succ n ih =>
    have h : 0<field n t := by rw [fieldPower];exact Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    rw [field,exponent_mul (by decide) h,ih]

theorem recoverField (n t : Nat) : unfield (field n t)=(n,t) := by
  rw [unfield,fieldDigit,fieldPower,Nat.mul_div_cancel_left _ (Nat.two_pow_pos _)]
  congr
  omega

end Rule30.DoubleRelay.Bobbin.Universal
