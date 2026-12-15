import Rule30.QuickStopFreeTwentyMask

/-! Each packed word is split into equal-width fields. A
shift by one field moves every candidate at once. -/
namespace Rule30.Quick.Stop.Free.Port.Lag20

variable {u k i t n : Nat}

private theorem compact (f : Nat → Nat) (h : ∀ j,f j<2^63) :
    spread f n<2^(63*n) := by
  induction n with
  | zero => simp [spread]
  | succ n ih =>
    rw [spread]
    apply Nat.or_lt_two_pow
    · rw [Nat.shiftLeft_eq,Nat.mul_succ 63 n,Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (by decide)
    exact Nat.lt_of_lt_of_le (h n) (Nat.pow_le_pow_right (by decide) (by omega))

set_option exponentiation.threshold 10000

theorem lamp_bound (b : Bool) : lamp b<2^width := by
  unfold lamp allBits width
  split <;> decide +kernel

theorem mask_bound (u t : Nat) (l : k<3) : mask u t k<2^width := by
  unfold mask
  split
  · exact lamp_bound _
  split
  · apply compact
    intro j
    have e : ∀ p : Fin 9,trip p.val<2^63 := by decide +kernel
    exact e ⟨3*(t-3)+k,by omega⟩
  apply compact
  intro j
  split <;> decide

theorem gathered (f : Nat → Nat) (h : ∀ j,f j<2^width) (l : i<width) :
    (collect f n).testBit (width*k+i)=if k<n then (f k).testBit i else false := by
  induction n with
  | zero => simp [collect]
  | succ n ih =>
    rw [collect,Nat.testBit_or,Nat.testBit_shiftLeft,ih]
    have w : i<9072 := l
    by_cases p : k<n
    · rw [if_pos p,if_pos (by omega),decide_eq_false (show ¬width*k+i≥width*n by
        unfold width;omega)]
      simp
    by_cases a : k=n
    · subst k
      rw [if_neg p,if_pos (by omega),decide_eq_true (by omega),Nat.add_sub_cancel_left]
      simp
    have m : width≤width*k+i-width*n := by unfold width;omega
    rw [if_neg p,if_neg (by omega),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (h n) (Nat.pow_le_pow_right (by decide) m))]
    simp

theorem wall (u t : Nat) (h : t<18) (l : i<width) :
    (column u 0).testBit (width*t+i)=(periodic u t).testBit i := by
  rw [column,gathered (periodic u) (fun j => mask_bound u (j%11) (by decide : 0<3)) l,if_pos h]

theorem margin (u t : Nat) (h : t<17) (l : i<width) :
    (collect (seen u) 17).testBit (width*t+i)=(seen u t).testBit i := by
  rw [gathered (seen u) (fun j => mask_bound (k:=(if j<11 then 1 else 2)) u (j%11) (by split <;> decide)) l,if_pos h]

theorem block (m : Nat) (l : i<width) :
    (m &&& allBits).testBit i=m.testBit i := by rw [Nat.testBit_and,all l,Bool.and_true]

theorem limited (m : Nat) : m &&& allBits<2^width :=
  Nat.and_lt_two_pow _ (lamp_bound true)

theorem get (u t k : Nat) (l : i<width) :
    (cell u t k).testBit i=(row u t).testBit (width*k+i) := by
  rw [cell,block _ l,Nat.testBit_shiftRight]

end Rule30.Quick.Stop.Free.Port.Lag20
