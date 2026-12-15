import Rule30.QuickStopFreeFreshMask

/-! Packed inverse images of a Rule 30 step. A lane address stores
one bit to the west of the window and one bit to its east. Bit j
is toggled by the disjunction of the next two address bits. -/
namespace Rule30.Quick.Stop.Free.Port.Fresh

variable {x p j r n z : Nat}

theorem shade_bit (l : p<2^(j+r+1)) (h : p.testBit j=false) :
    (shade j r).testBit p=true := by
  induction r generalizing p with
  | zero =>
    simp only [Nat.add_zero,Nat.pow_succ] at l
    have a : p<2^j := by
      apply Nat.lt_of_not_ge
      intro c
      obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le c
      rw [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (by omega)] at h
      contradiction
    simp [shade,full,a]
  | succ r ih =>
    rw [shade,duplicate,Nat.testBit_or]
    by_cases a : p<2^(j+r+1)
    · simp [ih a h]
    obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt a)
    rw [show j+(r+1)+1=j+r+1+1 by omega,Nat.pow_succ] at l
    rw [Nat.testBit_two_pow_add_gt (by omega)] at h
    simp [Nat.add_sub_cancel_left,ih (p := q) (show q<2^(j+r+1) by omega) h]

theorem even_bit (l : p<2^n) (a : j<n) (h : p.testBit j=false) :
    (even n j).testBit p=true := by
  exact shade_bit (by rwa [show j+(n-j-1)+1=n by omega]) h

theorem odd_bit (l : p<2^n) (a : j<n) (h : p.testBit j=true) :
    (odd n j).testBit p=true := by
  obtain ⟨q,rfl⟩ := Nat.exists_eq_add_of_le (Nat.testBit_implies_ge h)
  rw [Nat.testBit_two_pow_add_eq,Bool.not_eq_true'] at h
  simp [odd,Nat.add_sub_cancel_left]
  exact even_bit (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) l) a h

private theorem toggle (h : p.testBit j=false) :
    2^j+p=p ^^^ 2^j := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor,Nat.testBit_two_pow]
  rcases Nat.lt_trichotomy i j with r|rfl|r
  · simp [Nat.testBit_two_pow_add_gt r,show j≠i by omega]
  · simp [Nat.testBit_two_pow_add_eq]
  simp only [show j≠i by omega,decide_false,Bool.xor_false]
  have e : (2^j+p)/2^(j+1)=p/2^(j+1) := by
    rw [Nat.pow_succ,←Nat.div_div_eq_div_mul,←Nat.div_div_eq_div_mul,
      Nat.add_div_left _ (Nat.two_pow_pos _)]
    rw [Nat.testBit_to_div_mod,decide_eq_false_iff_not] at h
    omega
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le r
  rw [Nat.add_comm _ k, Nat.testBit_add, e, ←Nat.testBit_add]

private theorem low_bit (l : p<2^(n+2)) (a : j<n) (h : p.testBit j=false)
    (w : (p.testBit (j+1) || p.testBit (j+2))=true) :
    (lo n j).testBit p=true := by
  rw [lo,Nat.testBit_and,Nat.testBit_or,even_bit l (by omega) h]
  rcases Bool.or_eq_true_iff.mp w with w|w
  · simp [odd_bit l (by omega) w]
  simp [odd_bit l (by omega) w]

def toggleAt (p j : Nat) :=
  if (p.testBit (j+1) || p.testBit (j+2)) then p ^^^ 2^j else p

theorem flip_bit (l : p<2^(n+2)) (a : j<n)
    (e : z.testBit (toggleAt p j)=true) :
    (flip n j z).testBit p=true := by
  rw [flip,Nat.testBit_or,Nat.testBit_or]
  unfold toggleAt at e
  split at e
  next w =>
    cases h : p.testBit j with
    | false =>
      rw [← toggle h] at e
      simp [e,low_bit l a h w]
    | true =>
      let q := p ^^^ 2^j
      have f : q.testBit j=false := by simp [q,h,Nat.testBit_two_pow]
      have u : q<2^(n+2) := Nat.xor_lt_two_pow l
        (Nat.pow_lt_pow_of_lt (by decide) (by omega))
      have v : (q.testBit (j+1) || q.testBit (j+2))=true := by
        simp [q,Nat.testBit_two_pow,show j≠j+2 by omega,w]
      have b : 2^j+q=p := by
        rw [toggle f]
        simp [q,Nat.xor_assoc]
      have g := low_bit u a f v
      rw [←b,Nat.testBit_shiftLeft]
      change z.testBit q=true at e
      simp [Nat.add_sub_cancel_left,g,e]
  next w =>
    simp only [Bool.or_eq_true,not_or] at w
    have u := even_bit l (j:=j+1) (by omega) (Bool.eq_false_iff.mpr w.1)
    have v := even_bit l (j:=j+2) (by omega) (Bool.eq_false_iff.mpr w.2)
    simp [e,keep,u,v]

end Rule30.Quick.Stop.Free.Port.Fresh
