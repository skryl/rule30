import Rule30.CompassQueueFlareResendRiseRoute
import Rule30.ForwardLoomBobbinBits

/-! Encode the exact one-position FIFO of Bobbin in base eight. Each pop advances a dyadic moving clock by a positive duration. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin

open Fast (Clock Top)
open ForwardLoom.Bobbin (source)
open ForwardLoom.Bobbin.Fifo (Digit Tape pop put scan turns drains)
open Pulse (Word)
set_option Elab.async false
abbrev Memory := ForwardLoom.Bobbin.Fifo.State
abbrev removeOne := ForwardLoom.Bobbin.Fifo.pop
abbrev appendDigits := ForwardLoom.Bobbin.Fifo.put
abbrev advanceTag := ForwardLoom.Bobbin.Fifo.next
variable {c : Clock} {s y : Memory} {k i j t n : Nat}

/-- Keep the next write position in the lowest octal digit. -/
def tag (q : Digit) := [5,1,2,3,6][q.val]!
def emptyTag (q : Digit) := 4*[4,1,0,2,3][q.val]!
def digit (r : Digit) := [5,3,2,1,4][r.val]!

def digits : Tape → Nat
  | [] => 0
  | r::rs => digit r + 8*digits rs

def value (s : Memory) :=
  if s.ones=[] then emptyTag s.write else tag s.write+8*digits s.ones
def size (s : Memory) := 5+2*value s
def age (k : Nat) (s : Memory) := 2^(3*k)*size s

theorem tagBound (q : Digit) : tag q<7 := by decide +revert
theorem digitBound (r : Digit) : 0<digit r ∧ digit r<6 := by decide +revert

theorem uniqueDigits (a b : Tape) (e : digits a=digits b) : a=b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons r u => have := digitBound r;rw [digits,digits] at e;omega
  | cons r u ih =>
    have := digitBound r
    cases b with
    | nil => rw [digits,digits] at e;omega
    | cons q v =>
      have l := digitBound q
      rw [digits,digits] at e
      have w : ∀ q r : Digit, digit q=digit r → q=r := by decide +kernel
      rw [w r q (by omega),ih v (by omega)]

theorem emptyMod (s : Memory) : value s%4=0 ↔ s.ones=[] := by
  rw [value]
  split
  · rename_i h;exact iff_of_true (by unfold emptyTag;omega) h
  rename_i h
  have g : ∀ q : Digit, tag q%4≠0 := by decide +kernel
  have := g s.write
  exact iff_of_false (by omega) h

theorem unique (e : size s=size y) : s=y := by
  have a : value s=value y := by unfold size at e;omega
  have z : s.ones=[] ↔ y.ones=[] := by rw [←emptyMod,←emptyMod,a]
  obtain ⟨q,x⟩ := s
  obtain ⟨r,w⟩ := y
  change x=[] ↔ w=[] at z
  by_cases v : x=[]
  · have f := z.mp v
    subst x w
    have u : ∀ q r : Digit, emptyTag q=emptyTag r → q=r := by decide +kernel
    rw [u q r (by exact a)]
  have f : w≠[] := fun p => v (z.mpr p)
  have l := tagBound q
  have b := tagBound r
  simp only [value,v,f,if_false] at a
  have u : ∀ q r : Digit, tag q=tag r → q=r := by decide +kernel
  rw [u q r (by omega),uniqueDigits x w (by omega)]

theorem count (w : Tape) :
    2^w.length≤8*digits w+1 ∧ digits w<2^(3*w.length) := by
  induction w with
  | nil => decide
  | cons r w ih =>
    have q := digitBound r
    rw [List.length_cons,Nat.pow_succ,Nat.mul_succ 3,Nat.pow_add,show 2^3=8 by decide,digits]
    omega

theorem room (e : c.E=age 0 s) : s.ones.length≤c.E.log2 := by
  have v := (count s.ones).1
  rw [e,age,Nat.mul_zero,Nat.pow_zero,Nat.one_mul,size,value,Nat.le_log2 (by split <;> omega)]
  split
  · rename_i p;rw [p];simp;omega
  omega

theorem width (s : Memory) (l : s.ones.length≤n) :
    size s<2^(3*n+6) := by
  have a := tagBound s.write
  have b := Nat.lt_of_lt_of_le (count s.ones).2 (Nat.pow_le_pow_right
    (show 0<2 by decide) (show 3*s.ones.length≤3*n by omega))
  have q : ∀ r : Digit, emptyTag r≤16 := by decide +kernel
  have := q s.write
  rw [size,value,Nat.pow_add,show 2^6=64 by decide]
  split <;> omega

private theorem appended (v w : Tape) : digits v+digits w≤digits (v++w) := by
  induction v with
  | nil => simp [digits]
  | cons r v ih => rw [List.cons_append,digits,digits];omega

theorem increasing (k : Nat) (s : Memory) : age k s<age (k+1) (removeOne s) := by
  rw [age,age,Nat.mul_succ 3,Nat.pow_add,show 2^3=8 by decide,Nat.mul_assoc]
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos _)
  obtain ⟨q,w⟩ := s
  cases w with
  | nil =>
    change size ⟨q,[]⟩<8*size ⟨q,[]⟩
    unfold size;omega
  | cons r v =>
    have g : ∀ q r : Digit,5+2*(tag q+8*digit r) <
        8*(5+2*(8*digits (appendDigits q r))) := by decide +kernel
    have h := g q r
    have u := appended v (appendDigits q r)
    change 5+2*(tag q+8*digits (r::v)) <
      8*(5+2*value ⟨advanceTag q r,v++appendDigits q r⟩)
    rw [digits,value]
    dsimp only
    split
    · rename_i e
      rw [e,digits] at u
      omega
    omega

theorem grows (s : Memory) : (removeOne s).ones.length≤s.ones.length+1 := by
  obtain ⟨q,w⟩ := s
  cases w with
  | nil => exact Nat.le_succ _
  | cons r v =>
    have g : ∀ q r : Digit, (appendDigits q r).length≤2 := by decide +kernel
    change (v++appendDigits q r).length≤(r::v).length+1
    rw [List.length_append,List.length_cons]
    have := g q r
    omega

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Bobbin
