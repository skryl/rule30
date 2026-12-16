import Std

/-! The low-to-high address sweep on a finite list. A surviving
marker at step d is exactly a multiple of 2^d. The midpoint's first
set bit ends the sweep without access to an external width counter. -/
namespace Rule30.DoubleRelay.Bobbin.Weave.Index

variable {α β : Type}

def active (d i : Nat) := decide (i%2^d=0)

theorem active_zero (i : Nat) : active 0 i=true := by simp [active,Nat.mod_one]
theorem active_head (d : Nat) : active d 0=true := by simp [active,Nat.mod_one]

theorem active_next (d i : Nat) :
    active (d+1) i=(active d i && !(i.testBit d)) := by
  rw [active,active,Nat.testBit_to_div_mod,Nat.pow_succ]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not]
  have a := Nat.mod_mul_right_mod i (2^d) 2
  have b := Nat.mod_mul_right_div_self i (2^d) 2
  constructor
  · intro h
    rw [h,Nat.zero_mod] at a
    rw [h,Nat.zero_div] at b
    omega
  rintro ⟨h,j⟩
  have c := Nat.div_add_mod (i%(2^d*2)) (2^d)
  have e : i%(2^d*2)/2^d=0 := by omega
  rw [e,Nat.mul_zero,a,h] at c
  omega

theorem toggle (d i : Nat) :
    (i+1).testBit d=(i.testBit d ^^ active d (i+1)) := by
  rw [active,Nat.testBit_to_div_mod,Nat.testBit_to_div_mod]
  by_cases h : (i+1)%2^d=0
  · rw [Nat.succ_div_of_mod_eq_zero h,decide_eq_true h]
    apply Bool.eq_iff_iff.mpr
    simp
    omega
  rw [Nat.succ_div_of_mod_ne_zero h,decide_eq_false h]
  simp

theorem last (k d : Nat) (_l : d<k+1) :
    (2^k : Nat).testBit d=decide (d=k) := by simp [Nat.testBit_two_pow,eq_comm]

theorem origin (k i : Nat) (l : i<2^k) :
    active k i=decide (i=0) := by rw [active,Nat.mod_eq_of_lt l]

def array (n : Nat) (x : Nat → α) := (List.range n).map x

@[simp] theorem array_zero (x : Nat → α) : array 0 x=[] := rfl

theorem array_succ (n : Nat) (x : Nat → α) :
    array (n+1) x=array n x++[x n] := by
  rw [array,List.range_succ,List.map_append];rfl

@[simp] theorem array_length (n : Nat) (x : Nat → α) : (array n x).length=n := by
  simp [array]

theorem array_ext (n : Nat) (x y : Nat → α) (h : ∀i<n,x i=y i) :
    array n x=array n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [array_succ,array_succ,ih (fun i l => h i (by omega)),h n (by omega)]

theorem array_map (n : Nat) (x : Nat → α) (f : α → β) :
    (array n x).map f=array n (fun i => f (x i)) := by
  rw [array,List.map_map];rfl

theorem each (n : Nat) (x : Nat → α) (f : α → List β) (y : Nat → β)
    (h : ∀i<n,f (x i)=[y i]) : (array n x).flatMap f=array n y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [array_succ,array_succ,List.flatMap_append,ih (fun i l => h i (by omega)),
        List.flatMap_cons,h n (by omega)]
    rfl

theorem expand_map (n : Nat) (x : Nat → α) (f : α → List β) (y : Nat → β)
    (h : ∀i<n,f (x i)=[y (2*i),y (2*i+1)]) :
    (array n x).flatMap f=array (2*n) y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [array_succ,List.flatMap_append,ih (fun i l => h i (by omega)),
        List.flatMap_cons,h n (by omega),Nat.mul_succ,
        show 2*n+2=2*n+1+1 by omega,array_succ,array_succ,List.append_assoc]
    rfl

end Rule30.DoubleRelay.Bobbin.Weave.Index
