import Rule30.TwoExpandSignalHalt

namespace Rule30.Two.Expand.Signal
open Motion Reflect ReturnMemory
variable {x : Row} {b : Bool} {y : Tape} {k n w z : Nat}

namespace Stop

/-! A physical intervention exchanges the data dates and changes the
halt signal through the same register. -/

theorem strip_live (s : Switch) (f : Nat → Bool) (n : Nat) (r : Scripted)
    (h : Live x 0 true (chain s (strip f n r))) :
    Live (run x (177*n)) 0 (value f n) (chain s r) := by
  induction n generalizing r with
  | zero => exact h
  | succ n ih =>
    rw [strip] at h
    have v := ih _ h
    rw [chain] at v
    have u := v.next
    rw [←run_add,test_eq,show (cmd (test (f n))).ticks=177 by cases f n <;> rfl] at u
    rw [Nat.mul_succ,value]
    exact u

def residual (b : Bool) (k : Nat) :=
  if b then Mode.set::duet k else Mode.set::.flip::duet k

def lead (b : Bool) : Nat := if b then 177 else 354

theorem before (f : Nat → Bool) (s : Switch) (n k : Nat)
    (h : Live x 0 true (chain s (program f n k))) :
    ∃ j, 177*j+lead (value f n)=177*(n+1) ∧ run x (177*j) (-3)=true ∧
      Live (change (run x (177*j))) 0 true (chain s (residual (value f n) k)) := by
  cases a : value f n with
  | true =>
    have e := strip_live s f n (.flip::duet k) h
    rw [a,chain] at e
    exact ⟨n,by unfold lead;simp;omega,switch e⟩
  | false =>
    cases n with
    | zero => contradiction
    | succ n =>
      have u : f n=true ∧ value f n=true := by rw [value] at a;simpa using a
      rw [program,strip,u.1,show test true=.flip from rfl] at h
      have e := strip_live s f n (.flip::.flip::duet k) h
      rw [u.2,chain] at e
      exact ⟨n,by unfold lead;simp;omega,switch e⟩

theorem suffix_time (b : Bool) (k : Nat) :
    elapsed (residual b k)=lead b+elapsed (duet k) := by
  cases b <;> simp only [residual,lead,if_true,if_false,Bool.false_eq_true,elapsed,
    show (cmd .set).ticks=177 from rfl,show (cmd .flip).ticks=177 from rfl] <;> omega

theorem suffix_bit (b : Bool) (k : Nat) : result (residual b k) true=b := by
  cases b <;> simp only [residual,if_true,if_false,Bool.false_eq_true,result,restored] <;> rfl

theorem suffix_date (b : Bool) (k t : Nat) :
    Hit (residual b k) true t ↔
      (t=lead b ∧ b=true) ∨ (t=lead b+177*179+179*(k+1) ∧ b=false) := by
  have a : peek (duet k)=.flip := rfl
  have d : (cmd .set).act true=true := rfl
  have e : (cmd .flip).act true=false := rfl
  cases b <;> simp [residual,Hit,a,d,e,dates,lead,show (cmd .set).ticks=177 from rfl,
    show (cmd .flip).ticks=177 from rfl] <;> omega

end Stop

end Rule30.Two.Expand.Signal
