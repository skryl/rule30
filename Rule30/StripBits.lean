import Rule30.Basic

/-!
Thirteen cells have 8,192 possible values. Represent a set of patterns as
one natural number, with a set bit for each allowed pattern. A reversible
controlled toggle acts on the entire set by exchanging pairs of bits.
This file proves the bit operations used by the spacetime search.
-/
namespace Rule30.StripBits

abbrev Pattern := Nat → Bool

def number (x : Pattern) : Nat → Nat
  | 0 => 0
  | n+1 => if x n then 2^n + number x n else number x n

def Has (s : Nat) (x : Pattern) := s.testBit (number x 13) = true

theorem small (x : Pattern) (n : Nat) : number x n < 2^n := by
  induction n with
  | zero => simp [number]
  | succ n ih =>
    rw [number, Nat.pow_succ]
    split <;> omega

theorem label (x : Pattern) (n j : Nat) (lt : j < n) :
    (number x n).testBit j = x j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases eq : j=n
    · subst j
      rw [number]
      cases h : x n <;> simp [Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow (small x n)]
    have lo : j < n := by omega
    rw [number]
    split
    · rw [Nat.testBit_two_pow_add_gt lo,ih lo]
    · exact ih lo

set_option exponentiation.threshold 9000

def all : Nat := 2^8192 - 1

theorem full (x : Pattern) : all.testBit (number x 13) = true := by
  rw [all,Nat.testBit_two_pow_sub_one,decide_eq_true]
  exact small x 13

/-- Make the stripe where bit j is set, over all n-bit indices. -/
def stripe (j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => if j=n then (2^(2^n) - 1) <<< (2^n)
           else let s := stripe j n
                s ||| (s <<< (2^n))

theorem stripe_bit (j n a : Nat) :
    (stripe j n).testBit a = (decide (a<2^n) && a.testBit j) := by
  induction n generalizing a with
  | zero =>
    rw [stripe,Nat.zero_testBit]
    by_cases lt : a<2^0
    · rw [show a=0 by omega,Nat.zero_testBit,Bool.and_false]
    simp [lt]
  | succ n ih =>
    rw [stripe,Nat.pow_succ]
    by_cases lt : a<2^n
    · have big : a<2^n*2 := by omega
      by_cases h : j=n
      · subst j
        simp [Nat.testBit_lt_two_pow lt,show ¬a≥2^n by omega]
      simp [h,ih,lt,big,show ¬a≥2^n by omega]
    have ge : a≥2^n := by omega
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le ge
    have sub : 2^n+b-2^n=b := by omega
    by_cases hi : b<2^n
    · have hh : 2^n+b<2^n*2 := by omega
      by_cases h : j=n
      · subst j
        simp [sub,hi,hh,Nat.testBit_two_pow_add_eq,Nat.testBit_lt_two_pow hi]
      by_cases lo : j<n
      · simp [sub,h,lt,hh,hi,ih,Nat.testBit_two_pow_add_gt lo]
      have bd := Nat.pow_le_pow_right (show 0<2 by decide) (show n+1≤j by omega)
      rw [Nat.pow_succ] at bd
      simp [sub,h,ih,lt,hi,hh,Nat.testBit_lt_two_pow (show 2^n+b<2^j by omega),
        Nat.testBit_lt_two_pow (show b<2^j by omega)]
    have far : ¬2^n+b<2^n*2 := by omega
    split <;> simp [sub,ih,lt,hi,far]

/-- The division is just an efficient way to repeat the block of bits. -/
def mask (i : Nat) := (all / (2^(2^(i%13))+1)) <<< (2^(i%13))

theorem mask_bit (x : Pattern) (i : Nat) :
    (mask i).testBit (number x 13) = x (i%13) := by
  have eq : ∀ k : Fin 13, mask k.val = stripe k.val 13 := by decide +kernel
  have e := eq ⟨i%13,by omega⟩
  simp only [mask,Nat.mod_mod] at e
  rw [mask,e,stripe_bit,decide_eq_true (small _ _),Bool.true_and,label _ _ _ (by omega)]

def Apart (x y : Pattern) (i : Nat) :=
  ∀ j < 13, j ≠ i%13 → x j = y j

theorem same {x y : Pattern} (h : ∀ j < 13, x j = y j) : number x 13 = number y 13 := by
  suffices ∀ n ≤ 13, number x n = number y n from this _ (by decide)
  intro n
  induction n with
  | zero => exact fun _ => rfl
  | succ n ih =>
    intro b
    rw [number,number,h n (by omega),ih (by omega)]

theorem delta {x y : Pattern} {i : Nat} (h : Apart x y i)
    (hx : x (i%13) = false) (hy : y (i%13) = true) :
    number y 13 = 2^(i%13) + number x 13 := by
  suffices ∀ n ≤ 13, number y n = (if i%13<n then 2^(i%13) else 0) + number x n by
    simpa only [if_pos (show i%13<13 by omega)] using this 13 (by decide)
  intro n
  induction n with
  | zero => simp [number]
  | succ n ih =>
    intro b
    rw [number,number,ih (by omega)]
    by_cases eq : n=i%13
    · subst n
      simp [hx,hy]
    rw [h n (by omega) eq]
    split <;> split <;> split <;> omega

theorem Apart.symm {x y : Pattern} {i : Nat} (h : Apart x y i) : Apart y x i :=
  fun j hj d => (h j hj d).symm

variable {x y : Pattern} {s r i : Nat}

theorem Has.and {s r : Nat} (h : Has s x) (g : Has r x) : Has (s &&& r) x := by
  unfold Has at *
  rw [Nat.testBit_and,h,g];rfl

theorem Has.left (h : Has s x) : Has (s ||| r) x := by
  unfold Has at *
  rw [Nat.testBit_or,h];rfl

theorem Has.right (h : Has r x) : Has (s ||| r) x := by
  unfold Has at *
  rw [Nat.testBit_or,h,Bool.or_true]

theorem unchanged (h : Apart x y i) (eq : x (i%13)=y (i%13)) (hx : Has s x) :
    Has s y := by
  have ne : number x 13 = number y 13 := same (by
    intro j hj
    by_cases e : j=i%13
    · exact e.symm ▸ eq
    exact h _ hj e)
  unfold Has
  rw [← ne]; exact hx

def exchange (i s : Nat) :=
  let k := 2^(i%13)
  ((s &&& mask i) >>> k) ||| ((s &&& (all ^^^ mask i)) <<< k)

theorem exchanged (h : Apart x y i) (ne : x (i%13) ≠ y (i%13)) (hx : Has s x) :
    Has (exchange i s) y := by
  unfold exchange
  unfold Has at *
  cases a : x (i%13) <;> cases b : y (i%13) <;> try exact False.elim (ne (a.trans b.symm))
  · apply Has.right
    unfold Has
    rw [Nat.testBit_shiftLeft,delta h a b,decide_eq_true (by omega),
        show 2^(i%13)+number x 13-2^(i%13)=number x 13 by omega,
        Nat.testBit_and,hx,Nat.testBit_xor,full,mask_bit,a]
    rfl
  · apply Has.left
    unfold Has
    rw [Nat.testBit_shiftRight,←delta h.symm b a,Nat.testBit_and,hx,mask_bit,a]
    rfl

def forget (i s : Nat) := s ||| exchange i s

theorem loose (h : Apart x y i) (hx : Has s x) : Has (forget i s) y := by
  by_cases eq : x (i%13)=y (i%13)
  · exact Has.left (unchanged h eq hx)
  exact Has.right (exchanged h eq hx)

/-- Update one bit with the OR of the two following bits as control. -/
def gate (i s : Nat) :=
  let on := mask (i+1) ||| mask (i+2)
  (s &&& (all ^^^ on)) ||| exchange i (s &&& on)

theorem gated (h : Apart x y i)
    (e : y (i%13) = localRule (x (i%13)) (x ((i+1)%13)) (x ((i+2)%13)))
    (hx : Has s x) : Has (gate i s) y := by
  let on := mask (i+1) ||| mask (i+2)
  have test : on.testBit (number x 13) = (x ((i+1)%13) || x ((i+2)%13)) := by
    rw [Nat.testBit_or,mask_bit,mask_bit]
  unfold localRule at e
  rw [← test] at e
  change Has ((s &&& (all ^^^ on)) ||| exchange i (s &&& on)) y
  cases a : on.testBit (number x 13) with
  | false =>
    rw [a,Bool.xor_false] at e
    apply Has.left
    apply unchanged h e.symm
    apply hx.and
    unfold Has
    rw [Nat.testBit_xor,full,a]; rfl
  | true =>
    rw [a,Bool.xor_true] at e
    apply Has.right
    apply exchanged h _ (hx.and a)
    rw [e]
    cases x (i%13) <;> decide

end Rule30.StripBits
