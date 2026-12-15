import Rule30.TwoSixValveTrackResult

/-!
A chain of one-bit divide-by-two gates. The read port supplies
a Boolean event. A false event leaves every latch untouched.
No elapsed time enters the update.
-/
namespace Rule30.Two.Six.Valve.Learn
open Arithmetic (Tape)

/-- Little-endian latches, with a separate output carry. -/
def tick : List Bool → Bool → List Bool × Bool
  | [], b => ([],b)
  | x::xs, b =>
    let y := tick xs (x && b)
    ((x ^^ b)::y.1,y.2)

def value : List Bool → Nat
  | [] => 0
  | x::xs => x.toNat+2*value xs

def count (x : Tape) : Nat → Nat
  | 0 => 0
  | n+1 => count x n+(x n).toNat

def watch (x : Tape) (i : Nat) : Nat → List Bool × Bool
  | 0 => (List.replicate i false,true)
  | n+1 => tick (watch x i n).1 (x n)

theorem size (xs : List Bool) (b : Bool) : (tick xs b).1.length=xs.length := by
  induction xs generalizing b with
  | nil => rfl
  | cons _ _ ih => simp only [tick,List.length_cons,ih]

theorem quiet (xs : List Bool) : tick xs false=(xs,false) := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [tick,ih]

theorem bound (xs : List Bool) : value xs<2^xs.length := by
  induction xs with
  | nil => decide
  | cons x xs ih =>
    rw [value,List.length_cons,Nat.pow_succ]
    cases x <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

theorem carry (xs : List Bool) (b : Bool) :
    value (tick xs b).1+2^xs.length*(tick xs b).2.toNat=value xs+b.toNat := by
  induction xs generalizing b with
  | nil => simp [tick,value]
  | cons x xs ih =>
    have e := ih (x && b)
    simp only [tick,value,List.length_cons,Nat.pow_succ,
      Nat.mul_right_comm (2^xs.length) 2]
    cases x <;> cases b <;> simp only [Bool.toNat_true,Bool.toNat_false,Bool.and_true,Bool.and_false,
      Bool.false_and,Bool.true_and,Bool.xor_true,Bool.xor_false,Bool.not_false,Bool.not_true] at e ⊢ <;>
      omega

theorem wrapped (xs : List Bool) (b : Bool) :
    (value xs+b.toNat)%2^xs.length=value (tick xs b).1 := by
  have h := bound (tick xs b).1
  rw [size] at h
  rw [←carry,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]

theorem emitted (xs : List Bool) (b : Bool) :
    (tick xs b).2=true ↔ b=true ∧ (value xs+b.toNat)%2^xs.length=0 := by
  rw [wrapped]
  cases b with
  | false => simp [quiet]
  | true =>
    have e := carry xs true
    have g := bound xs
    cases y : (tick xs true).2 <;> rw [y] at e <;> simp only [Bool.toNat_true,Bool.toNat_false] at e <;> simp <;> omega

theorem width (x : Tape) (i t : Nat) : (watch x i t).1.length=i := by
  induction t with
  | zero => simp [watch]
  | succ _ ih => rw [watch,size,ih]

theorem reset (i : Nat) : value (List.replicate i false)=0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [List.replicate_succ,value,ih];rfl

theorem accumulated (x : Tape) (i t : Nat) : value (watch x i t).1=count x t%2^i := by
  induction t with
  | zero => simp only [watch,reset,count,Nat.zero_mod]
  | succ _ ih => rw [watch,←wrapped,width,ih,Nat.mod_add_mod,count]

theorem fired (x : Tape) (i t : Nat) :
    (watch x i (t+1)).2=true ↔ x t=true ∧ 2^i ∣ count x (t+1) := by
  rw [watch,emitted,width,accumulated,Nat.mod_add_mod,count,Nat.dvd_iff_mod_eq_zero]

end Rule30.Two.Six.Valve.Learn
