import Rule30.DoubleRelayBobbinUniversalPrimeDefs

/-! All six zero tests use literal modular arithmetic. The small
finite tables check that no product of nonzero residues vanishes. -/
namespace Rule30.DoubleRelay.Bobbin.Universal
set_option Elab.async false
set_option maxHeartbeats 3000000

private abbrev Prime (n : Nat) :=
  ∀a b : Fin n,a.val*b.val%n=0 ↔ a.val=0 ∨ b.val=0

private theorem product {n : Nat} (h : Prime n) (l : 1<n) (a b : Nat) :
    a*b%n=0 ↔ a%n=0 ∨ b%n=0 := by
  rw [Nat.mul_mod]
  have d : 0<n := by omega
  exact h ⟨a%n,Nat.mod_lt a d⟩ ⟨b%n,Nat.mod_lt b d⟩

private theorem power {n : Nat} (h : Prime n) (l : 1<n) (a k : Nat) :
    a^k%n=0 ↔ a%n=0 ∧ k≠0 := by
  induction k with
  | zero => rw [Nat.pow_zero,Nat.mod_eq_of_lt l];simp
  | succ k ih =>
    rw [Nat.pow_succ,product h l,ih]
    simp;omega

theorem testP (p x y i s t : Nat) :
    pack p x y i s t%7=0 ↔ p≠0 := by
  have h : Prime 7 := by decide +kernel
  have l : 1<7 := by decide
  simp [pack,product h l,power h l]

theorem testX (p x y i s t : Nat) :
    pack p x y i s t%11=0 ↔ x≠0 := by
  have h : Prime 11 := by decide +kernel
  have l : 1<11 := by decide
  simp [pack,product h l,power h l]

theorem testY (p x y i s t : Nat) :
    pack p x y i s t%13=0 ↔ y≠0 := by
  have h : Prime 13 := by decide +kernel
  have l : 1<13 := by decide
  simp [pack,product h l,power h l]

theorem testI (p x y i s t : Nat) :
    pack p x y i s t%2=0 ↔ i≠0 := by
  have h : Prime 2 := by decide +kernel
  have l : 1<2 := by decide
  simp [pack,product h l,power h l]

theorem testS (p x y i s t : Nat) :
    pack p x y i s t%3=0 ↔ s≠0 := by
  have h : Prime 3 := by decide +kernel
  have l : 1<3 := by decide
  simp [pack,product h l,power h l]

theorem testT (p x y i s t : Nat) :
    pack p x y i s t%5=0 ↔ t≠0 := by
  have h : Prime 5 := by decide +kernel
  have l : 1<5 := by decide
  simp [pack,product h l,power h l]

end Rule30.DoubleRelay.Bobbin.Universal
