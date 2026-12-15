import Rule30.QuickStopFreeFreshFlip

/-! The easternmost bit is unrestricted. Copy the smaller mask four
times and toggle addresses from high to low. Each toggle tests two
bits that have already been processed in the forward direction. -/
namespace Rule30.Quick.Stop.Free.Port.Fresh

variable {x p y j r n z : Nat}

theorem equal_bits (a : x<2^n) (b : y<2^n)
    (e : ∀i, i<n → x.testBit i=y.testBit i) : x=y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases h : i<n
  · exact e i h
  have d := Nat.pow_le_pow_right (by decide : 0<2) (Nat.le_of_not_lt h)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a d),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b d)]

private theorem duplicate_bit (a : p<2^(n+1)) (h : x.testBit (p%2^n)=true) :
    (duplicate x (2^n)).testBit p=true := by
  by_cases c : p<2^n
  · rw [Nat.mod_eq_of_lt c] at h
    simp [duplicate,h]
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt c)
  rw [Nat.pow_succ] at a
  rw [Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)] at h
  simp [duplicate,Nat.add_sub_cancel_left,h]

private theorem stay (a : j≠r) : (toggleAt p j).testBit r=p.testBit r := by
  unfold toggleAt
  split <;> simp [Nat.testBit_two_pow,a]

private theorem turn :
    (toggleAt p j).testBit j=localRule (p.testBit j) (p.testBit (j+1)) (p.testBit (j+2)) := by
  unfold toggleAt localRule
  split <;> rename_i h
  · simp [h,Nat.testBit_two_pow]
  simp [Bool.eq_false_iff.mpr h]

theorem fold_bit (ar : r≤n) (a : p<2^(n+2)) (b : y<2^n) (e : x.testBit y=true)
    (c : ∀ i, i<n → y.testBit i=if i<n-r then p.testBit i else
      localRule (p.testBit i) (p.testBit (i+1)) (p.testBit (i+2))) :
    (fold n x r).testBit p=true := by
  induction r generalizing p with
  | zero =>
    rw [fold]
    apply duplicate_bit a
    apply duplicate_bit (Nat.mod_lt _ (Nat.two_pow_pos _))
    have h : (p%2^(n+1))%2^n=y := by
      apply equal_bits (Nat.mod_lt _ (Nat.two_pow_pos _)) b
      intro i u
      simp [c i u,u,show i<n+1 by omega]
    rwa [h]
  | succ r ih =>
    let j := n-(r+1)
    have l : j<n := by unfold j;omega
    have w : toggleAt p j<2^(n+2) := by
      unfold toggleAt
      split
      · exact Nat.xor_lt_two_pow a (Nat.pow_lt_pow_of_lt (by decide) (by omega))
      exact a
    rw [fold]
    refine flip_bit a l (ih (by omega) w ?_)
    intro i hi
    rw [c i hi]
    rcases Nat.lt_trichotomy i j with s|rfl|s
    · rw [if_pos s,if_pos (by unfold j at s;omega),stay (by omega)]
    · rw [if_neg (Nat.lt_irrefl _),if_pos (by unfold j;omega),turn]
    rw [if_neg (Nat.not_lt_of_ge (Nat.le_of_lt s)),if_neg (by unfold j at s;omega),
      stay (by omega),stay (by omega),stay (by omega)]

end Rule30.Quick.Stop.Free.Port.Fresh
