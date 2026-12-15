import Rule30.TwoExpandSignalStrip

namespace Rule30.Two.Expand.Signal
open Motion Reflect ReturnMemory
variable {x : Row} {b : Bool} {y : Tape} {k n w z : Nat}

variable {Q : Type}

/-- The scale is common to every instruction and operand. -/
def scale := 6*177*179

def thirds (i : Nat) := decide (i%3=1)

theorem by_three (n : Nat) : value thirds n=decide (n%3≠2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [value,ih,thirds]
    by_cases h : n%3=1
    · simp [h,show (n+1)%3=2 by omega]
    simp [h,show (n+1)%3≠2 by omega]

theorem by_two (n : Nat) : value (fun _ => true) n=decide (n%2=0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [value,ih]
    by_cases h : n%2=0
    · simp [h,show (n+1)%2≠0 by omega]
    simp [h,show (n+1)%2=0 by omega]

theorem always (n : Nat) : value (fun _ => false) n=true := by
  cases n <;> rfl

def binary (n : Nat) (testX : Bool) :=
  program (fun _ => testX) (3*179*n-1) (177*(3*n-1)-1)

def ternary (n : Nat) :=
  program thirds (4*179*n-1) (177*(2*n-1)-1)

def instruction (n : Nat) : Order Q → Scripted
  | .even _ _ => binary n true
  | .triple _ _ => ternary n
  | .double _ => binary n false
  | .halt => duet 0

theorem binary_gain (pos : 0<n) (t : Nat) :
    Hit (binary n true) true t ↔
    t=scale*((if n%2=0 then 3*(n/2) else 2*n)-n) := by
  rw [binary,output,by_two]
  simp only [decide_eq_true_eq,decide_eq_false_iff_not,scale]
  split <;> rename_i e
  · have p : (3*179*n-1)%2≠0 := by omega
    simp [p]
    omega
  have p : (3*179*n-1)%2=0 := by omega
  simp [p]
  omega

theorem triple_gain (pos : 0<n) (t : Nat) :
    Hit (ternary n) true t ↔
    t=scale*((if n%3=0 then 5*(n/3) else 2*n)-n) := by
  rw [ternary,output,by_three]
  simp only [decide_eq_true_eq,decide_eq_false_iff_not,scale]
  split <;> rename_i e
  · have p : (4*179*n-1)%3=2 := by omega
    simp [p]
    omega
  have p : (4*179*n-1)%3≠2 := by omega
  simp [p]
  omega

theorem gain (op : Order Q) (q : Q) (pos : 0<n) (t : Nat) :
    Hit (instruction n op) true t ↔ t=scale*((op.apply (q,n)).2-n) := by
  cases op with
  | double u =>
    rw [instruction,binary,output,always]
    simp [Order.apply,scale]
    omega
  | even u v =>
    rw [instruction,binary_gain pos,Order.apply]
    split <;> rfl
  | triple u v =>
    rw [instruction,triple_gain pos,Order.apply]
    split <;> rfl
  | halt => simp [instruction,dates,Order.apply]

theorem event (op : Order Q) (q : Q) (pos : 0<n)
    (h : Live x 0 true (preload (instruction n op))) (t : Nat) :
    alarm.fires (run x t) ↔ t=scale*((op.apply (q,n)).2-n) :=
  (trace _ h t).trans (gain op q pos t)

end Rule30.Two.Expand.Signal
