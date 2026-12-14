import Rule30.CompassSweepAction

/-!
Promotion consumes one zero. The command on the remaining zeros
ends on a multiple of 2^(j+1). Adding 2^j there restores exactly
the promoted binary bit. No bound on the number of promotions is
used in the restoration or the progress proof.
-/

namespace Rule30.Rotor.Front.Pair.Compass.Sweep
open Gray (index)

theorem divisible {n j : Nat} (h : j=index n) :
    2^(j+1) ∣ step (n+2^j) := by
  have a := (Gray.promoted h).1
  have b := begins (n+2^j)
  apply Nat.dvd_of_mod_eq_zero
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow]
  by_cases p : i<j+1
  · rw [lower (by omega),small (by omega)];simp
  rw [decide_eq_false p];simp

theorem restore {n j : Nat} (h : j=index n) (p : j<target n) :
    step n=step (n+2^j)+2^j := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Turn.binary (divisible h),flip,flip,promote h p,Gray.bitShift h]
  exact (show ∀ a b c : Bool, (a ^^ b)=(((a ^^ c) ^^ b) ^^ c) by decide) _ _ _

theorem command {motive : Nat → Prop}
    (finish : ∀ n j, j=index n → j=target n → motive n)
    (again : ∀ n j, j=index n → j<target n → motive (n+2^j) → motive n)
    (n : Nat) : motive n := by
  have a (r n : Nat) (p : target n-index n≤r) : motive n := by
    induction r generalizing n with
    | zero =>
      have := begins n
      exact finish n _ rfl (by omega)
    | succ r ih =>
      by_cases h : index n=target n
      · exact finish n _ rfl h
      have := begins n
      have u := (Gray.promoted (show index n=index n from rfl)).1
      have s : index n<target n := by omega
      apply again n _ rfl s
      apply ih
      rw [promote rfl s]
      omega
  exact a _ n (Nat.le_refl _)

theorem progress (n : Nat) : n<step n := by
  induction n using command with
  | finish n j h p => rw [ends h p];omega
  | again n j h p ih => have := Nat.two_pow_pos j;rw [restore h p];omega

end Rule30.Rotor.Front.Pair.Compass.Sweep
