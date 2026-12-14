import Rule30.ForwardQuarter

/-!
Closed 54-cell prefixes in parallel, with two low guard bits per
lane. Prove the packed operation against individual Rule 30 states
before using kernel reduction to check a full return.
-/
namespace Rule30.ForwardMux
open RingScan
open ForwardWall (Through)

def bundle (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => bundle f k ||| ((f k % 2^54) <<< (56*k+2))

def guards := bundle (fun _ => 2^54-1) 128
def move (x : Nat) := (x ^^^ ((x <<< 1) ||| (x <<< 2))) &&& guards

def block (x : Nat) : Nat → Nat
  | 0 => move x
  | k+1 => block (block x k) k

def Lane (v k : Nat) (x : Tape) :=
  ∀ j<56, v.testBit (56*k+j)=(decide (2≤j) && x (j-2))

variable {x : Tape} {v i j k n : Nat}

theorem clear (f : Nat → Nat) (e : 56*n≤i) : (bundle f n).testBit i=false := by
  induction n with
  | zero => simp [bundle]
  | succ n ih =>
    rw [bundle,Nat.testBit_or,ih (by omega),Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow,
      decide_eq_false (show ¬i-(56*n+2)<54 by omega)]
    simp

theorem bundled (f : Nat → Nat) (e : k<n) : Lane (bundle f n) k (f k).testBit := by
  intro j h
  induction n with
  | zero => omega
  | succ n ih =>
    rw [bundle,Nat.testBit_or,Nat.testBit_shiftLeft]
    by_cases l : k=n
    · subst k
      rw [clear f (show 56*n≤56*n+j by omega),Bool.false_or,Nat.testBit_mod_two_pow,
        show 56*n+j-(56*n+2)=j-2 by omega,decide_eq_true (show j-2<54 by omega),
        Bool.true_and]
      simp
    rw [ih (by omega),decide_eq_false (by omega : ¬56*k+j≥56*n+2),Bool.false_and,
      Bool.or_false]

theorem guard (e : k<128) (l : j<56) :
    guards.testBit (56*k+j)=decide (2≤j) := by
  rw [guards,bundled _ e j l,Nat.testBit_two_pow_sub_one,
    decide_eq_true (show j-2<54 by omega),Bool.and_true]

theorem Lane.step (h : Lane v k x) (e : k<128) : Lane (move v) k (push x) := by
  intro j l
  rw [move,Nat.testBit_and,guard e l]
  by_cases a : j<2
  · rw [decide_eq_false (by omega : ¬2≤j),Bool.and_false,Bool.false_and]
  rw [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft,
    decide_eq_true (by omega : 56*k+j≥1),decide_eq_true (by omega : 56*k+j≥2),
    show 56*k+j-1=56*k+(j-1) by omega,show 56*k+j-2=56*k+(j-2) by omega,
    h _ l,h (j-1) (by omega),h (j-2) (by omega)]
  match j with
  | 0 | 1 => omega
  | 2 | 3 => simp [push]
  | i+4 => simp [push]

theorem Lane.run (h : Lane v k x) (e : k<128) (n : Nat) :
    Lane (block v n) k (steps x (2^n)) := by
  induction n generalizing v x with
  | zero => exact h.step e
  | succ n ih =>
    rw [block,Nat.pow_succ,Nat.mul_two,steps_add]
    exact ih (ih h)

def exps (t : Nat) := (List.range 16).filter t.testBit

def total : List Nat → Nat
  | [] => 0
  | a::s => 2^a+total s

def travel (x : Nat) : List Nat → Nat
  | [] => x
  | a::s => travel (block x a) s

def group (f : Nat → Nat) := bundle (fun i => if i<32 then f i else 0) 128
def select (mask : Nat) := bundle (fun _ => mask) 128
def Equation (t mask : Nat) (f g : Nat → Nat) :=
  travel (group f) (exps t) &&& select mask = group g &&& select mask

theorem Lane.travel (h : Lane v k x) (e : k<128) (s : List Nat) :
    Lane (ForwardMux.travel v s) k (steps x (total s)) := by
  induction s generalizing v x with
  | nil => exact h
  | cons a s ih =>
    rw [ForwardMux.travel,total,steps_add]
    exact ih (h.run e _)

theorem grouped (f : Nat → Nat) (e : k<32) : Lane (group f) k (f k).testBit := by
  have h := bundled (fun i => if i<32 then f i else 0) (show k<128 by omega)
  simpa only [if_pos e,group] using h

theorem checked {t mask : Nat} {f g : Nat → Nat}
    (c : Equation t mask f g) (a : total (exps t)=t) (e : k<32)
    (l : j<54) (r : mask.testBit j=true) :
    steps (f k).testBit t j=(g k).testBit j := by
  have u : k<128 := by omega
  have h := (grouped f e).travel u (exps t)
  rw [a] at h
  have z := congrArg (fun x : Nat => x.testBit (56*k+(j+2))) c
  have d : j+2<56 := by omega
  dsimp only at z
  rw [Nat.testBit_and,Nat.testBit_and,h _ d,grouped g e _ d,select,bundled _ u _ d,
    decide_eq_true (show 2≤j+2 by omega),Nat.add_sub_cancel,r] at z
  simpa using z

end Rule30.ForwardMux
