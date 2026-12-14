import Rule30.TransitPanelCheck

/-!
Interleave the 16 temporal phases of the long wall. Each phase
contributes a 32-bit block of simultaneous receivers every 16 ticks.
-/
namespace Rule30.Transit.Panel.Packed
open Plan.Packed (ones_bit)

private theorem trim_bit (s n k i : Nat) (hi : i<16*s) :
    (trim s n).testBit (16*s*k+i)=(decide (k<2^n) && decide (i<s)) := by
  induction n generalizing k with
  | zero =>
    rw [trim,ones_bit,Nat.pow_zero]
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.mul_succ,decide_eq_false (by omega),decide_eq_false (by omega)]
      rfl
  | succ n ih =>
    simp only [trim,Nat.testBit_or,Nat.testBit_shiftLeft,ih]
    by_cases h : k<2^n
    · have le := Nat.mul_le_mul_left (16*s) h
      rw [Nat.mul_succ] at le
      rw [decide_eq_true h,decide_eq_false (show ¬16*s*k+i≥16*s*2^n by omega),
        decide_eq_true (show k<2^(n+1) by rw [Nat.pow_succ];omega)]
      simp
    have le := Nat.mul_le_mul_left (16*s) (Nat.le_of_not_lt h)
    have eq : 16*s*k+i-16*s*2^n=16*s*(k-2^n)+i := by rw [Nat.mul_sub];omega
    rw [decide_eq_false h,decide_eq_true (show 16*s*k+i≥16*s*2^n by omega),eq,ih]
    simp [show k-2^n<2^n ↔ k<2^(n+1) by rw [Nat.pow_succ];omega]

private theorem spread_bit (w s n k i : Nat) (hi : i<16*s) :
    (spread w s n).testBit (16*s*k+i)=
      (decide (k<2^n) && decide (i<s) && w.testBit (s*k+i)) := by
  induction n generalizing s k i with
  | zero =>
    rw [spread,Nat.testBit_and,ones_bit,Nat.pow_zero]
    cases k with
    | zero => simp [Bool.and_comm]
    | succ k =>
      rw [Nat.mul_succ,decide_eq_false (by omega),decide_eq_false (by omega)]
      simp
  | succ n ih =>
    simp only [spread,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,trim_bit s _ _ _ hi]
    by_cases bad : ¬i<s
    · simp [bad]
    have hi' : i<s := by omega
    by_cases miss : ¬k<2^(n+1)
    · simp [miss]
    have hk : k<2^(n+1) := by omega
    simp only [decide_eq_true hi',decide_eq_true hk,Bool.and_true,Bool.true_and]
    have hs := Nat.lt_of_le_of_lt (Nat.zero_le i) hi'
    have ht : k/2<2^n := by rw [Nat.pow_succ] at hk;omega
    rcases show k=2*(k/2) ∨ k=2*(k/2)+1 by omega with h|h
    · generalize k/2=m at ht h
      rw [h,show 16*s*(2*m)+i=16*(2*s)*m+i by
        rw [← Nat.mul_assoc,← Nat.mul_assoc];simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm],
        ih _ _ _ (by omega),decide_eq_true ht,decide_eq_true (by omega),
        show s*(2*m)=2*s*m by rw [← Nat.mul_assoc,Nat.mul_comm s 2]]
      cases m with
      | zero => simp [show ¬ i≥15*s by omega]
      | succ m =>
        rw [Nat.mul_succ (16*(2*s)),show 16*(2*s)*m+16*(2*s)+i-15*s=
          16*(2*s)*m+(17*s+i) by omega,ih _ _ _ (by omega),
          decide_eq_false (show ¬17*s+i<2*s by omega)]
        simp
    generalize k/2=m at ht h
    rw [h,show 16*s*(2*m+1)+i=16*(2*s)*m+(16*s+i) by
      rw [Nat.mul_add,← Nat.mul_assoc];simp [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm,Nat.add_assoc],
      ih _ _ _ (by omega),decide_eq_false (show ¬16*s+i<2*s by omega),
      decide_eq_true (show 16*(2*s)*m+(16*s+i)≥15*s by omega),
      show 16*(2*s)*m+(16*s+i)-15*s=16*(2*s)*m+(s+i) by omega,
      ih _ _ _ (by omega),decide_eq_true ht,decide_eq_true (by omega),
      show s*(2*m+1)+i=2*s*m+(s+i) by
        rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_one,Nat.mul_comm s 2,Nat.add_assoc]]
    simp

private theorem mix (j n k s r : Nat) (nn : n≤16) (kk : k<2048) (ss : s<16) (rr : r<32) :
    (feed j n).testBit (32*(16*k+s)+r)=
      (decide (s<n) && (wall s).testBit (r+2*(16*k+s)+j)) := by
  induction n with
  | zero => simp [feed]
  | succ n ih =>
    rw [feed,Nat.testBit_or,Nat.testBit_shiftLeft,ih (by omega)]
    rcases Nat.lt_trichotomy s n with h|h|h
    · rw [decide_eq_true h,decide_eq_true (show s<n+1 by omega)]
      cases k with
      | zero =>
        rw [decide_eq_false (show ¬32*(16*0+s)+r≥32*n by omega)]
        simp
      | succ k =>
        rw [spray,show 32*(16*(k+1)+s)+r-32*n=16*32*k+(512+32*s+r-32*n) by omega,
          spread_bit _ _ _ _ _ (by omega),
          decide_eq_false (show ¬512+32*s+r-32*n<32 by omega)]
        simp
    · subst n
      rw [decide_eq_false (Nat.lt_irrefl s),decide_eq_true (show s<s+1 by omega),
        decide_eq_true (show 32*(16*k+s)+r≥32*s by omega),spray,
        show 32*(16*k+s)+r-32*s=16*32*k+r by omega,
        spread_bit _ _ _ _ _ (by omega),decide_eq_true (show k<2^11 from kk),
        decide_eq_true rr,Nat.testBit_shiftRight,
        show 2*s+j+(32*k+r)=r+2*(16*k+s)+j by omega]
      simp
    rw [decide_eq_false (show ¬s<n by omega),decide_eq_false (show ¬s<n+1 by omega),
      spray,show 32*(16*k+s)+r-32*n=16*32*k+(32*s+r-32*n) by omega,
      spread_bit _ _ _ _ _ (by omega),decide_eq_false (show ¬32*s+r-32*n<32 by omega)]
    simp

theorem feed_bit (j t r : Nat) (small : t<ticks) (rr : r<32) :
    (feed j 16).testBit (32*t+r)=(wall t).testBit (r+2*t+j) := by
  have v := mix j 16 (t/16) (t%16) r (by decide) (by unfold ticks at small;omega)
    (by omega) rr
  rw [Nat.div_add_mod,decide_eq_true (show t%16<16 by omega),Bool.true_and] at v
  simpa only [wall,Nat.mod_mod] using v

end Rule30.Transit.Panel.Packed
