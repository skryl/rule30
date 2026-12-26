import Rule30.SuccinctBalanceCheckGroups

/-! The only extra variable copy count has a binary representation bounded by the source code length plus a constant. -/
namespace Rule30.Succinct.Charge.Check.Compact
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 5300

theorem exponentBound (v : Word) : v.width+1≤2^v.code.length := by
  induction v with
  | lit v =>
    simp only [Word.width,Word.code,List.length_cons,List.length_append,number_length]
    exact Nat.le_trans (Nat.lt_log2_self : v.length<2^(v.length.log2+1))
      (Nat.pow_le_pow_right (by decide) (by omega))
  | join u v a b =>
    simp only [Word.width,Word.code,List.length_cons,List.length_append]
    suffices u.width+v.width+1≤2^(u.code.length+v.code.length) from
      Nat.le_trans this (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.pow_add]
    apply Nat.le_trans _ (Nat.mul_le_mul a b)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    omega
  | copies n v h =>
    simp only [Word.width,Word.code,List.length_cons,List.length_append,number_length]
    have l : n+1≤2^(n.log2+1) := Nat.lt_log2_self
    suffices n*v.width+1≤2^(n.log2+1+v.code.length) from
      Nat.le_trans this (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.pow_add]
    apply Nat.le_trans _ (Nat.mul_le_mul l h)
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one]
    omega

theorem reserveBound (v : Word) : (reserve v.width).log2≤13+v.code.length := by
  have g := (bounds (29*v.width)).2
  have d := exponentBound v
  have l : reserve v.width<2^(13+v.code.length) := by
    rw [Nat.pow_add,show 2^13=8192 by decide]
    unfold reserve
    omega
  by_cases e : reserve v.width=0
  · rw [e,Nat.log2_zero];omega
  have h := (Nat.log2_lt e).mpr l
  omega

end Rule30.Succinct.Charge.Check.Compact
