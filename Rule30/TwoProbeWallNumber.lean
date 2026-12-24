import Rule30.TwoProbeWallControl

/-! Encode two counters and the age of the computation in a single distance. -/
namespace Rule30.Two.ProbeWall
set_option Elab.async false

def code (t x y : Nat) := 5 * 7^t * 2^x * 3^y

theorem positive (t x y : Nat) : 0<code t x y :=
  Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
    (Nat.pow_pos (by decide))) (Nat.pow_pos (by decide))

theorem oddPower (a b : Nat) (e : a%2=1) : a^b%2=1 := by
  induction b with
  | zero => rfl
  | succ b ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih,e]

theorem seven (n : Nat) : 7^n%3=1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

theorem two (n : Nat) : 2^n%3=1 ∨ 2^n%3=2 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_mod]
    rcases ih with h|h <;> rw [h] <;> decide

theorem raisedX (t x y : Nat) : code t (x+1) y = 2*code t x y := by
  unfold code
  rw [Nat.pow_succ]
  ac_rfl

theorem raisedY (t x y : Nat) : code t x (y+1) = 3*code t x y := by
  unfold code
  rw [Nat.pow_succ]
  ac_rfl

theorem aged (t x y : Nat) : code (t+1) x y = 7*code t x y := by
  unfold code
  rw [Nat.pow_succ]
  ac_rfl

theorem testX (t x y : Nat) : (residue (code t x y)).val%2=0 ↔ 0<x := by
  have e (n : Nat) : (residue n).val%2=n%2 := by simp only [residue];omega
  rw [e]
  cases x with
  | zero =>
    rw [code,Nat.pow_zero,Nat.mul_one,Nat.mul_mod,oddPower 3 y (by decide),
      Nat.mul_mod 5,oddPower 7 t (by decide)]
    decide
  | succ x =>
    rw [raisedX]
    omega

theorem testY (t x y : Nat) : (residue (code t x y)).val%3=0 ↔ 0<y := by
  have e (n : Nat) : (residue n).val%3=n%3 := by simp only [residue];omega
  rw [e]
  cases y with
  | zero =>
    rw [code,Nat.pow_zero,Nat.mul_one,Nat.mul_mod,Nat.mul_mod 5,seven]
    rcases two x with h|h <;> rw [h] <;> decide
  | succ y =>
    rw [raisedY]
    omega

end Rule30.Two.ProbeWall
