import Rule30.Cascade

/-!
Solve one Rule 30 step backwards on a row with a blank right exterior.
The tape is indexed from right to left, beginning with ray zero.
Every finite scan will later be realized by *forward* ordinary ticks.
-/
namespace Rule30.RingScan

abbrev Tape := Nat → Bool

inductive Carry where
  | cold | warm | hot
  deriving DecidableEq, Repr

open Carry

def Carry.bit : Carry → Bool
  | hot => true
  | _ => false

def Carry.opened (q : Carry) := q != cold

def Carry.next : Carry → Bool → Carry
  | cold, false => cold
  | warm, false | hot, false => hot
  | cold, true => hot
  | warm, true => cold
  | hot, true => warm

def state (x : Tape) : Nat → Carry
  | 0 => cold
  | i+1 => (state x i).next (x i)

def scan (x : Tape) : Tape := fun i => (state x (i+1)).bit

def push (x : Tape) : Tape
  | 0 => x 0
  | 1 => x 1 ^^ x 0
  | i+2 => x (i+2) ^^ (x (i+1) || x i)

def passes (x : Tape) : Nat → Tape
  | 0 => x
  | n+1 => scan (passes x n)

def steps (x : Tape) : Nat → Tape
  | 0 => x
  | n+1 => push (steps x n)

theorem signal (q : Carry) (b : Bool) :
    (q.next b).bit=(b ^^ q.opened) ∧
    (q.next b).opened=((q.next b).bit || q.bit) := by
  cases q <;> cases b <;> decide

theorem emitted (x : Tape) (i : Nat) : scan x i=(x i ^^ (state x i).opened) :=
  (signal (state x i) (x i)).1

theorem open_next (x : Tape) (i : Nat) :
    (state x (i+1)).opened=(scan x i || (state x i).bit) :=
  (signal (state x i) (x i)).2

theorem invert (x : Tape) : push (scan x)=x := by
  funext i
  match i with
  | 0 => rw [push,emitted];simp [state,Carry.opened]
  | 1 =>
    rw [push,emitted,open_next (i:=0)]
    simp [state,Carry.bit,Bool.xor_assoc]
  | i+2 =>
    rw [push,emitted,open_next]
    change ((x (i+2) ^^ (scan x (i+1) || scan x i)) ^^ (scan x (i+1) || scan x i))=_
    simp [Bool.xor_assoc]

theorem unique (x y : Tape) (e : push x=push y) : x=y := by
  funext i
  induction i using Nat.strongRecOn with
  | ind i ih =>
    have a := congrFun e i
    match i with
    | 0 => exact a
    | 1 =>
      rw [push,push,ih 0 (by decide)] at a
      exact Bool.xor_left_inj.mp a
    | i+2 =>
      rw [push,push,ih (i+1) (by omega),ih i (by omega)] at a
      exact Bool.xor_left_inj.mp a

theorem recover (x : Tape) : scan (push x)=x := unique _ _ (invert _)

theorem steps_add (x : Tape) (n m : Nat) : steps x (n+m)=steps (steps x n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc,steps,steps,ih]

theorem passes_add (x : Tape) (n m : Nat) : passes x (n+m)=passes (passes x n) m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [← Nat.add_assoc,passes,passes,ih]

theorem cancel (x : Tape) (n : Nat) : steps (passes x n) n=x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [passes,show n+1=1+n by omega,steps_add]
    change steps (push (scan (passes x n))) n=x
    rw [invert,ih]

theorem reverse_cancel (x : Tape) (n : Nat) : passes (steps x n) n=x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [steps,show n+1=1+n by omega,passes_add]
    change passes (scan (push (steps x n))) n=x
    rw [recover,ih]

end Rule30.RingScan
