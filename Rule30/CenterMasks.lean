import Rule30.CenterGap

/-!
Bit-parallel preimages of sets of n-cell prefixes. Bit u of a set
records whether the prefix u is allowed. The permutation acts on all
2^(n+2) possible neighborhoods, including the input and exterior bit.
-/

namespace Rule30.Center.Masks

def full (n : Nat) := 2^(2^n)-1

def repeatBlock (w a : Nat) : Nat → Nat
  | 0 => a % 2^w
  | n+1 =>
    let v := repeatBlock w a n
    v ||| (v <<< (w*2^n))

def zeroes (n k : Nat) := repeatBlock (2^(k+1)) (full k) (n-(k+1))

variable {x y j k n u w : Nat}

theorem full_bit (n j : Nat) : (full n).testBit j = decide (j < 2^n) := by
  rw [full,Nat.testBit_two_pow_sub_one]

theorem repeat_bit (w a n j : Nat) :
    (repeatBlock w a n).testBit j = (decide (j<w*2^n) && a.testBit (j%w)) := by
  induction n generalizing j with
  | zero =>
    rw [repeatBlock,Nat.testBit_mod_two_pow]
    by_cases h : j<w
    · simp [h,Nat.mod_eq_of_lt h]
    · simp [h]
  | succ n ih =>
    rw [repeatBlock,Nat.testBit_or,Nat.testBit_shiftLeft,ih,ih,Nat.pow_succ,← Nat.mul_assoc]
    by_cases h : j<w*2^n
    · simp [h,show j<w*2^n*2 by omega,show ¬j ≥ w*2^n by omega]
    · rw [Nat.sub_mul_mod (Nat.le_of_not_gt h)]
      simp [h,show j ≥ w*2^n by omega,show j-w*2^n<w*2^n ↔ j<w*2^n*2 by omega]

private theorem half (x k : Nat) :
    x.testBit k = decide (2^k ≤ x%2^(k+1)) := by
  rw [Nat.testBit_to_div_mod,Nat.pow_succ,← Nat.mod_mul_right_div_self]
  have lt := Nat.mod_lt x (show 0 < 2^k*2 by have := Nat.two_pow_pos k; omega)
  have small : x%(2^k*2)/2^k < 2 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),Nat.mul_comm 2 (2^k)]
    exact lt
  have low := Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)
    (x:=x%(2^k*2)) (y:=1)
  rw [Nat.one_mul] at low
  exact decide_eq_decide.mpr (by omega)

theorem zeroes_bit (hk : k<n) (hj : j<2^n) :
    (zeroes n k).testBit j = !j.testBit k := by
  rw [zeroes,repeat_bit,← Nat.pow_add, Nat.add_sub_of_le hk,
    decide_eq_true hj,Bool.true_and,full_bit,half]
  by_cases h : j%2^(k+1)<2^k
  · simp [h,show ¬ 2^k ≤ j%2^(k+1) by omega]
  simp [h,show 2^k ≤ j%2^(k+1) by omega]

/-- Toggle bit k in the index wherever the next two bits have nonzero OR. -/
def layer (n k a : Nat) :=
  let idle := zeroes n (k+1) &&& zeroes n (k+2)
  let active := full n ^^^ idle
  let lo := zeroes n k
  (a &&& idle) ||| ((a >>> (2^k)) &&& lo &&& active) |||
    ((a <<< (2^k)) &&& (full n ^^^ lo) &&& active)

private theorem flip (x k : Nat) :
    x ^^^ 2^k = if x.testBit k then x-2^k else x+2^k := by
  induction k generalizing x with
  | zero =>
    have q := Nat.xor_div_two (a:=x) (b:=1)
    have r := Nat.xor_mod_two_pow (a:=x) (b:=1) (n:=1)
    simp only [Nat.pow_one,Nat.reduceMod,Nat.reduceDiv,Nat.xor_zero] at q r
    rw [Nat.pow_zero,Nat.testBit_zero]
    rcases Nat.mod_two_eq_zero_or_one x with h|h
    · rw [h,Nat.zero_xor] at r
      rw [h]; simp; omega
    · rw [h,Nat.xor_self] at r
      rw [h]; simp; omega
  | succ k ih =>
    have q := Nat.xor_div_two (a:=x) (b:=2^(k+1))
    have r := Nat.xor_mod_two_pow (a:=x) (b:=2^(k+1)) (n:=1)
    rw [Nat.pow_one,show 2^(k+1)%2=0 by rw [Nat.pow_succ]; omega,Nat.xor_zero] at r
    rw [show 2^(k+1)/2 = 2^k by rw [Nat.pow_succ]; omega,ih] at q
    rw [Nat.testBit_succ]
    cases h : (x/2).testBit k with
    | false => rw [h] at q; rw [Nat.pow_succ] at *; simp only [Bool.false_eq_true,if_false] at *; omega
    | true =>
      have le : 2^k ≤ x/2 := Nat.le_of_not_gt fun lt => by
        rw [Nat.testBit_lt_two_pow lt] at h
        contradiction
      rw [h] at q
      rw [Nat.pow_succ] at *
      simp only [if_true] at *
      omega

def alter (x k : Nat) := if x.testBit (k+1) || x.testBit (k+2) then x ^^^ 2^k else x

theorem layer_bit (hk : k+2<n) (hj : j<2^n) (a : Nat) :
    (layer n k a).testBit j = a.testBit (alter j k) := by
  simp only [layer,Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftLeft,
    Nat.testBit_shiftRight, zeroes_bit (show k<n by omega) hj,
    zeroes_bit (show k+1<n by omega) hj,zeroes_bit hk hj,full_bit,decide_eq_true hj,alter,flip]
  cases h : j.testBit k
  · cases j.testBit (k+1) <;> cases j.testBit (k+2) <;> simp [Nat.add_comm]
  · have le : j ≥ 2^k := Nat.le_of_not_gt fun lt => by
      rw [Nat.testBit_lt_two_pow lt] at h
      contradiction
    cases j.testBit (k+1) <;> cases j.testBit (k+2) <;> simp [le]

theorem alter_at (x k : Nat) :
    (alter x k).testBit k = localRule (x.testBit k) (x.testBit (k+1)) (x.testBit (k+2)) := by
  rw [alter,localRule]
  cases x.testBit (k+1) <;> cases x.testBit (k+2) <;>
    simp [Nat.testBit_xor,Nat.testBit_two_pow]

theorem alter_other (ne : k ≠ j) (x : Nat) :
    (alter x k).testBit j = x.testBit j := by
  rw [alter]
  split <;> simp [Nat.testBit_xor,Nat.testBit_two_pow,ne]

/-- Precompose the membership table by a triangular permutation.
All bits in the range l through l+r-1 are updated at once. -/
def braid (n a : Nat) (l : Nat) : Nat → Nat
  | 0 => a
  | r+1 => layer n l (braid n a (l+1) r)

theorem braid_bit {r l : Nat} (space : l+r+2 ≤ n) (bound : x < 2^n) (a : Nat)
    (e : ∀ j, y.testBit j =
      if l ≤ j ∧ j < l+r then localRule (x.testBit j) (x.testBit (j+1)) (x.testBit (j+2))
      else x.testBit j) :
    (braid n a l r).testBit x = a.testBit y := by
  induction r generalizing x l with
  | zero =>
    have eq : y = x := Nat.eq_of_testBit_eq fun j => by rw [e,if_neg (by omega)]
    rw [braid,eq]
  | succ r ih =>
    rw [braid,layer_bit (by omega) bound]
    apply ih (by omega)
    · rw [alter]
      split
      · exact Nat.xor_lt_two_pow bound (Nat.lt_of_lt_of_le
          (show 2^l < 2^(l+1) by rw [Nat.pow_succ]; have := Nat.two_pow_pos l; omega)
          (Nat.pow_le_pow_right (by decide) (by omega)))
      · exact bound
    intro j
    rw [e,show l+(r+1) = l+1+r by omega]
    by_cases atL : l=j
    · subst j
      rw [if_pos (by omega),if_neg (by omega),alter_at]
    by_cases small : l+1 ≤ j ∧ j<l+1+r
    · rw [if_pos small,if_pos (by omega),alter_other atL,
          alter_other (show l≠j+1 by omega),alter_other (show l≠j+2 by omega)]
    rw [if_neg small,if_neg (by omega),alter_other atL]

private theorem compact_step (j k : Nat) :
    j%2^(k+1) = j%2^k + (if j.testBit k then 2^k else 0) := by
  rw [Nat.testBit_to_div_mod,Nat.pow_succ]
  have eq := Nat.mod_add_div (j%(2^k*2)) (2^k)
  rw [Nat.mod_mul_right_div_self,Nat.mod_mod_of_dvd _ (Nat.dvd_mul_right _ _)] at eq
  rcases Nat.mod_two_eq_zero_or_one (j/2^k) with h|h <;> simpa [h] using eq.symm

/-- Select the even bits and pack them into consecutive positions. -/
def compact (n a : Nat) : Nat → Nat
  | 0 => a &&& zeroes (n+1) 0
  | k+1 =>
    let v := compact n a k
    (v ||| (v >>> (2^k))) &&& zeroes (n+1) (k+1)

private theorem compact_bit (a : Nat) (width : k ≤ n) (hj : j+2^k ≤ 2^(n+1)) :
    (compact n a k).testBit j = ((!j.testBit k) && a.testBit (j+j%2^k)) := by
  have pos := Nat.two_pow_pos k
  induction k generalizing j with
  | zero =>
    rw [compact,Nat.testBit_and,zeroes_bit (by omega) (by omega)]
    simp [Bool.and_comm,Nat.mod_one]
  | succ k ih =>
    rw [compact,Nat.testBit_and,zeroes_bit (by omega) (by omega),Nat.testBit_or,
        Nat.testBit_shiftRight,Nat.add_comm (2^k)]
    rw [Nat.pow_succ] at hj
    have lower := ih (j:=j) (by omega) (by omega) (Nat.two_pow_pos k)
    have higher := ih (j:=j+2^k) (by omega) (by omega) (Nat.two_pow_pos k)
    rw [lower,higher,compact_step,Nat.add_mod_right,
        show (j+2^k).testBit k= !j.testBit k by rw [Nat.add_comm,Nat.testBit_two_pow_add_eq]]
    cases j.testBit k <;> simp [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm,Bool.and_comm]

theorem compact_even (a : Nat) (hj : j < 2^n) :
    (compact n a n).testBit j = a.testBit (2*j) := by
  rw [compact_bit _ (Nat.le_refl _) (by rw [Nat.pow_succ]; omega),Nat.testBit_lt_two_pow hj,
      Nat.mod_eq_of_lt hj,Nat.two_mul]
  rfl

def image (n a : Nat) := braid (n+2) (repeatBlock (2^n) a 2) 0 n

theorem image_bit (a : Nat) (c : Bool) (size : x < 2^(n+1)) :
    (image n a).testBit (c.toNat+2*x) = a.testBit (driven x c % 2^n) := by
  let z := c.toNat+2*x
  let m := (x ||| x/2) % 2^n
  have bound : z < 2^(n+2) := by
    unfold z
    rw [Nat.pow_succ]
    cases c <;> simp <;> omega
  have small := Nat.mod_lt (x ||| x/2) (Nat.two_pow_pos n)
  have sm : m < 2^(n+2) := Nat.lt_of_lt_of_le small (Nat.pow_le_pow_right (by decide) (by omega))
  have e (j : Nat) : (z ^^^ m).testBit j =
      if 0 ≤ j ∧ j < 0+n then localRule (z.testBit j) (z.testBit (j+1)) (z.testBit (j+2))
      else z.testBit j := by
    have eq : z/2 = x := by unfold z; cases c <;> simp <;> omega
    rw [Nat.testBit_xor]
    unfold m
    rw [Nat.testBit_mod_two_pow,Nat.testBit_or,Nat.testBit_succ,Nat.testBit_succ,
      Nat.testBit_succ,eq]
    by_cases h : j<n <;> simp [h,localRule]
  have smallBoth : z ^^^ m < 2^n*2^2 := by
    rw [← Nat.pow_add]
    exact Nat.xor_lt_two_pow bound sm
  rw [image,braid_bit (by omega) bound _ e,repeat_bit,decide_eq_true smallBoth,Bool.true_and]
  unfold driven m z
  rw [Nat.xor_mod_two_pow,Nat.mod_mod,← Nat.xor_mod_two_pow]

/-- All continuations of this prefix must land in the target set.
The two possible external bits occupy the two halves of the table. -/
def pre (n : Nat) (c : Bool) (a : Nat) :=
  let v := image n a
  compact n ((v &&& (v >>> 2^(n+1))) >>> c.toNat) n

theorem pre_bit (a : Nat) (c : Bool) (size : x < 2^(n+1))
    (inSet : (pre n c a).testBit (x%2^n) = true) :
    a.testBit (driven x c % 2^n) = true := by
  rw [pre,compact_even _ (Nat.mod_lt _ (Nat.two_pow_pos _)),Nat.testBit_shiftRight,
    Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at inSet
  rw [← image_bit a c size]
  by_cases small : x < 2^n
  · rw [Nat.mod_eq_of_lt small] at inSet
    exact inSet.1
  rw [Nat.pow_succ] at size
  have eq : x%2^n = x-2^n := by
    rw [Nat.mod_eq_sub_mod (by omega),Nat.mod_eq_of_lt (by omega)]
  rw [eq,Nat.pow_succ] at inSet
  have h := inSet.2
  rwa [show 2^n*2+(c.toNat+2*(x-2^n))=c.toNat+2*x by omega] at h

open Reverse

theorem word_next (x : Row) (i : Int) (n : Nat) :
    word (step x) (i+1) n =
      driven (word x (i+1) (n+1)) (x i) % 2^n := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_mod_two_pow]
  by_cases small : j < n
  · rw [decide_eq_true small,Bool.true_and,driven_bit,word_bit _ _ small,
      word_bit _ _ (by omega),word_bit _ _ (by omega),word_bit _ _ (by omega),step,
      show i+1+↑(j+1) = i+1+↑j+1 by omega]
    by_cases z : j=0
    · simp [z]
    rw [if_neg z,show i+1+↑(j-1)=i+1+↑j-1 by omega]
  · rw [← Nat.mod_eq_of_lt (short (step x) (i+1) n),Nat.testBit_mod_two_pow]
    simp [small]

theorem pre_step (x : Row) (i : Int) (n a : Nat)
    (inSet : (pre n (x i) a).testBit (word x (i+1) n) = true) :
    a.testBit (word (step x) (i+1) n) = true := by
  rw [word_next]
  exact pre_bit _ _ (short _ _ _) (by rwa [crop])

end Rule30.Center.Masks
