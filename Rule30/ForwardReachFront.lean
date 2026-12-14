import Rule30.ForwardReachWave

/-!
The old front travels through an empty interval. The part of a
front beyond ray zero is padded by zeros. This includes the
one-cell initial condition without an extra boundary assumption.
-/
namespace Rule30.ForwardReach
open RingScan ForwardWall

def behind (x : Tape) (f i : Nat) := if i≤f then x (f-i) else false

def Leading (x : Tape) (f w : Nat) := ∀ i<depth, behind x f i=w.testBit i

def Blank (x : Tape) (f d : Nat) := ∀ i, f<i → i<d → x i=false

def Beyond (x y : Tape) (f : Nat) := ∀ i, f<i → x i=y i

variable {x y : Tape} {f d w i t : Nat}

theorem behind_more (x : Tape) (f i : Nat) :
    behind (push x) (f+2) (i+2)=
      (behind x f i ^^ (behind x f (i+1) || behind x f (i+2))) := by
  by_cases l : f<i
  · simp [behind,show ¬ i≤f by omega,show ¬ i+1≤f by omega,
      show ¬ i+2≤f by omega]
  by_cases a : f=i
  · subst f
    simp [behind,push,show ¬i+1≤i by omega,show ¬i+2≤i by omega]
  by_cases b : f=i+1
  · subst f
    simp [behind,push,show i+1-i=1 by omega]
  rw [behind,behind,behind,behind,if_pos (by omega),if_pos (by omega),if_pos (by omega),
    if_pos (by omega),show f+2-(i+2)=f-(i+2)+2 by omega,
    show f-i=f-(i+2)+2 by omega,show f-(i+1)=f-(i+2)+1 by omega,push]

theorem Leading.bit (h : Leading x f w) (i : Nat) (a : i<depth) (b : i≤f) :
    x (f-i)=w.testBit i := by
  simpa only [behind,if_pos b] using h i a

theorem Leading.step (h : Leading x f w) (a : x (f+1)=false) (b : x (f+2)=false) :
    Leading (push x) (f+2) (rise w) := by
  intro i l
  rw [rise,Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true l,
    Bool.and_true,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftLeft]
  match i with
  | 0 =>
    have o : x f=w.testBit 0 := h.bit 0 (by decide) (by omega)
    simp [behind,push,a,b,o]
  | 1 =>
    have z := h 1 (by decide)
    have o : x f=w.testBit 0 := h.bit 0 (by decide) (by omega)
    cases f with
    | zero => simp_all [behind,push]
    | succ f =>
      rw [behind,if_pos (by omega)]
      simp only [behind,if_pos (show 1≤f+1 by omega)] at z
      change x f=w.testBit 1 at z
      simp [push,a,z,o]
  | i+2 =>
    rw [behind_more,h i (by omega),h (i+1) (by omega),h (i+2) l]
    simp

theorem Leading.copy (h : Leading x f w) (s : Through y x f) : Leading y f w := by
  intro i hi
  rw [←h i hi,behind,behind,s _ (by omega)]

theorem Leading.flip (h : Leading x f w) (l : 29≤f) :
    Leading (flipSite x (f-29)) f (change w) := by
  intro i hi
  rw [change,Nat.testBit_xor,Nat.testBit_two_pow,←h i hi]
  by_cases a : i=29
  · subst i
    simp [behind,flipSite,l]
  rw [decide_eq_false (by omega : ¬29=i),Bool.xor_false]
  by_cases b : i≤f
  · simp [behind,flipSite,b,show f-i≠f-29 by omega]
  simp [behind,b]

theorem Leading.travel (h : Leading x f w) (e : Edge x f) (t : Nat) :
    Leading (steps x t) (f+2*t) (flow w t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    rw [steps,flow,show f+2*(t+1)=f+2*t+2 by omega]
    exact ih.step ((e.march t).after _ (by omega)) ((e.march t).after _ (by omega))

theorem Blank.time (h : Blank x f d) (t : Nat) : Blank (steps x t) (f+2*t) d := by
  induction t with
  | zero => exact h
  | succ t ih =>
    intro i a b
    match i with
    | 0 | 1 => omega
    | k+2 =>
      rw [steps,push,ih (k+2) (by omega) b,ih (k+1) (by omega) (by omega),
        ih k (by omega) (by omega)]
      rfl

theorem Blank.carry (h : Blank x f d) (a : Leading x f w) (t : Nat)
    (l : f+2*t<d) : Leading (steps x t) (f+2*t) (flow w t) := by
  induction t with
  | zero => exact a
  | succ t ih =>
    rw [steps,flow,show f+2*(t+1)=f+2*t+2 by omega]
    exact (ih (by omega)).step (h.time t _ (by omega) (by omega))
      (h.time t _ (by omega) (by omega))

theorem Blank.marker (h : Blank x f d) (a : x d=true) (t : Nat) (l : f+2*t<d) :
    steps x t d=true := by
  induction t with
  | zero => exact a
  | succ t ih =>
    match d with
    | 0 | 1 => omega
    | d+2 =>
      rw [steps,push,ih (by omega),h.time t (d+1) (by omega) (by omega),
        h.time t d (by omega) (by omega)]
      rfl

theorem Beyond.time (h : Beyond x y f) (t : Nat) :
    Beyond (steps x t) (steps y t) (f+2*t) := by
  induction t with
  | zero => exact h
  | succ t ih =>
    intro i a
    match i with
    | 0 | 1 => omega
    | k+2 =>
      rw [steps,steps,push,push,ih (k+2) (by omega),ih (k+1) (by omega),ih k (by omega)]

theorem one_leads : Leading single 0 1 := by
  intro i _
  cases i with
  | zero => rfl
  | succ i =>
    have e : 1<2^(i+1) := by have := Nat.lt_two_pow_self (n:=i+1);omega
    rw [behind,if_neg (by omega),Nat.testBit_lt_two_pow e]

end Rule30.ForwardReach
