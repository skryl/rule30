import Rule30.TwoExpandSignalContinue

namespace Rule30.Two.Expand.Signal
open Motion Reflect ReturnMemory
variable {x : Row} {b : Bool} {y : Tape} {k n w z : Nat}

theorem copy_time (a : Mode) (n : Nat) (r : Scripted) :
    elapsed (copies a n r)=(cmd a).ticks*n+elapsed r := by
  induction n with
  | zero => simp [copies]
  | succ n ih => rw [grow,elapsed,ih,Nat.mul_succ];omega

theorem holds (k : Nat) (r : Scripted) :
    result (copies .hold k r) b=result r b := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [grow,result,show (cmd .hold).act b=b from Gate.holds _,ih]

theorem toggles (k : Nat) (r : Scripted) :
    result (copies .flip k r) b=result r (turnBit k b) := by
  induction k generalizing b with
  | zero => rfl
  | succ k ih =>
    have e : (cmd .flip).act b=(!b) := by cases b <;> rfl
    rw [grow,result,e,ih,alternate]

theorem restored (k : Nat) : result (duet k) b=b := by
  rw [duet,result,holds,toggles,result]
  cases b <;> rfl

theorem duet_time (k : Nat) : elapsed (duet k)=177*180+179*(k+1) := by
  rw [duet,elapsed,copy_time,copy_time,elapsed,
    show (cmd .flip).ticks=177 from rfl,show (cmd .hold).ticks=179 from rfl]
  omega

theorem strip_time (f : Nat → Bool) (n : Nat) (r : Scripted) :
    elapsed (strip f n r)=177*n+elapsed r := by
  induction n generalizing r with
  | zero => simp [strip]
  | succ n ih =>
    rw [strip,ih,elapsed,show (cmd (test (f n))).ticks=177 by cases f n <;> rfl]
    omega

theorem strip_result (f : Nat → Bool) (n : Nat) (r : Scripted) :
    result (strip f n r) true=result r (value f n) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih => rw [strip,ih,result,test_eq,value]

theorem returned (f : Nat → Bool) (n k : Nat) :
    result (program f n k) true=(!value f n) := by
  rw [program,strip_result,result,restored]
  cases value f n <;> rfl

theorem duration (f : Nat → Bool) (n k : Nat) :
    elapsed (program f n k)=177*(n+1)+177*180+179*(k+1) := by
  rw [program,strip_time,elapsed,duet_time,show (cmd .flip).ticks=177 from rfl]
  omega

/-- The detector's choice actually occupies site 1 after returning. -/
theorem retained (f : Nat → Bool) (n k : Nat) (r : Scripted)
    (h : Live x 0 true (preload (program f n k++(.hold::r)))) :
    run x (elapsed (program f n k)+179) 1=(!value f n) := by
  have e := (reuse _ _ h).read
  rwa [returned,Int.zero_add] at e

end Rule30.Two.Expand.Signal
