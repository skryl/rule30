import Rule30.CompassQueueDegreeLive
import Rule30.Cascade

/-!
Arithmetic progressions whose common difference has only digits
zero and one in base Q. The arithmetic makes each selected place a
copy instruction for an entire Queue word.

The finite coloring argument below uses the classical color-focusing
induction for van der Waerden's theorem. We keep the digit supports
of consecutive steps disjoint, so that adding steps needs no carry.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Mask
open Pulse (Word)

def weight (Q : Nat) : Word → Nat
  | [] => 0
  | b::w => b.toNat+Q*weight Q w

theorem zeros (Q h : Nat) : weight Q (List.replicate h false)=0 := by
  induction h with
  | zero => rfl
  | succ h ih => rw [List.replicate_succ,weight,ih,Nat.mul_zero];rfl

theorem join (Q : Nat) (u v : Word) :
    weight Q (u++v)=weight Q u+Q^u.length*weight Q v := by
  induction u with
  | nil => simp [weight]
  | cons b u ih =>
    rw [List.cons_append,weight,weight,ih,List.length_cons,Nat.pow_succ,
      Nat.mul_comm _ Q,Nat.mul_assoc Q,Nat.mul_add,Nat.add_assoc]

theorem bound (Q : Nat) (p : 2≤Q) (w : Word) : weight Q w<Q^w.length := by
  induction w with
  | nil => simp [weight]
  | cons b w ih =>
    have a := Nat.mul_le_mul_left Q ih
    rw [Nat.mul_succ] at a
    rw [weight,List.length_cons,Nat.pow_succ,Nat.mul_comm _ Q]
    have : b.toNat≤1 := by cases b <;> decide
    omega

def digits (Q h d : Nat) := ∃ w : Word, w.length=h ∧ weight Q w=d

theorem digits.nil (Q h : Nat) : digits Q h 0 :=
  ⟨_,List.length_replicate,zeros Q h⟩

theorem digits.sum {Q h u a b : Nat} (x : digits Q h a) (y : digits Q u b) :
    digits Q (h+u) (a+Q^h*b) := by
  obtain ⟨v,g,rfl⟩ := x
  obtain ⟨w,f,rfl⟩ := y
  exact ⟨v++w,by rw [List.length_append,g,f],by rw [join,g]⟩

theorem digits.low {Q h a : Nat} (x : digits Q h a) (u : Nat) : digits Q (h+u) a := by
  simpa using x.sum (digits.nil Q u)

theorem digits.high {Q u b : Nat} (x : digits Q u b) (h : Nat) :
    digits Q (h+u) (Q^h*b) := by
  simpa using (digits.nil Q h).sum x

theorem digits.less {Q h a : Nat} (x : digits Q h a) (p : 2≤Q) : a<Q^h := by
  obtain ⟨w,rfl,rfl⟩ := x
  exact bound Q p w

abbrev Paint := Nat → Nat
def colors (r : Nat) (f : Paint) := ∀ i, f i<r

def pack (r : Nat) (f : Paint) : Nat → Nat
  | 0 => 0
  | i+1 => r*pack r f i+f i

theorem compact {r : Nat} {f : Paint} (a : colors r f) (u : Nat) :
    pack r f u<r^u := by
  induction u with
  | zero => simp [pack]
  | succ u ih =>
    have b := Nat.mul_le_mul_left r ih
    rw [Nat.mul_succ] at b
    rw [pack,Nat.pow_succ,Nat.mul_comm _ r]
    have := a u
    omega

theorem same {r u : Nat} {f g : Paint} (a : colors r f) (b : colors r g)
    (h : pack r f u=pack r g u) (j : Nat) (l : j<u) : f j=g j := by
  induction u with
  | zero => omega
  | succ u ih =>
    rw [pack,pack] at h
    have p : 0<r := Nat.lt_of_le_of_lt (Nat.zero_le _) (a u)
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ l) with e|e
    · subst j
      have z := congrArg (·%r) h
      simpa only [Nat.mul_add_mod,Nat.mod_eq_of_lt (a u),Nat.mod_eq_of_lt (b u)] using z
    have z := congrArg (·/r) h
    dsimp only at z
    rw [Nat.mul_add_div p,Nat.mul_add_div p,Nat.div_eq_of_lt (a u),Nat.div_eq_of_lt (b u)] at z
    exact ih z e

def progression (Q k h w : Nat) (f : Paint) :=
  ∃ a d, 0<d ∧ digits Q h d ∧
    ∀ j<k, a+j*d≤w ∧ f (a+j*d)=f a

def fan (Q k n h w : Nat) (f : Paint) :=
  ∃ y, ∃ c : Paint, y≤w ∧ (∀ i j, i<j → j<n → c i≠c j) ∧
    ∀ i<n, ∃ a d, 0<d ∧ digits Q h d ∧ a+k*d=y ∧
      ∀ j<k, f (a+j*d)=c i

def copy (Q h : Nat) (f : Paint) (a : Nat) : Paint := fun j => f (Q^h*a+j)

def vector (Q h w r : Nat) (f : Paint) : Paint :=
  fun a => pack r (copy Q h f a) (w+1)

theorem coded {Q h w r : Nat} {f : Paint} (a : colors r f) :
    colors (r^(w+1)) (vector Q h w r f) :=
  fun _ => compact (fun _ => a _) _

end Rule30.Rotor.Front.Pair.Compass.Queue.Mask
