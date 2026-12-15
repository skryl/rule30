import Rule30.TwoExpandSignalResume

namespace Rule30.Two.Expand.Signal
open Motion Reflect ReturnMemory
variable {x : Row} {b : Bool} {y : Tape} {k n w z : Nat}

/-! One full Minsky instruction. Multipliers are measured in
sixths of N. Both DECJZ exits spend one factor of five. -/
variable {Q : Type}

def select (f : Nat → Bool) (a d n : Nat) :=
  program f (a*179*n-1) (177*(d*n-1)-1)

def source (n : Nat) : Instr Q → Scripted
  | .incX _ => select (fun _ => false) 3 3 n
  | .incY _ => select (fun _ => false) 3 9 n
  | .decX _ _ => select (fun _ => true) 9 15 n
  | .decY _ _ => select thirds 4 20 n
  | .halt => duet 0

def chosen (n : Nat) : Instr Q → Bool
  | .decX _ _ => decide (n%2=0)
  | .decY _ _ => decide (n%3=0)
  | .incX _ | .incY _ => false
  | .halt => true

def label (q : Q) (b : Bool) : Instr Q → Q
  | .decX u v | .decY u v => if b then u else v
  | .incX u | .incY u => u
  | .halt => q

def budget (n : Nat) : Instr Q → Nat
  | .incX _ => scale*n+177
  | .incY _ => scale*2*n+177
  | .decX _ _ | .decY _ _ => scale*4*n+177
  | .halt => 177*180+179

def delay (n : Nat) (i : Instr Q) :=
  match i with
  | .halt => 0
  | .decX _ _ => if chosen n i then scale*3*n/2 else scale*4*n
  | .decY _ _ => if chosen n i then scale*2*n/3 else scale*4*n
  | .incX _ => scale*n
  | .incY _ => scale*2*n

theorem common (i : Instr Q) (l : 0<n) : elapsed (source n i)=budget n i := by
  cases i <;> simp only [source,budget,select,duet_time,duration,scale] <;> omega

private theorem two_test (l : 0<n) :
    value (fun _ => true) (9*179*n-1)=(!decide (n%2=0)) := by
  rw [by_two]
  by_cases h : n%2=0
  · rw [decide_eq_true h,decide_eq_false (by omega : (9*179*n-1)%2≠0)]
    rfl
  rw [decide_eq_false h,decide_eq_true (by omega : (9*179*n-1)%2=0)]
  rfl

private theorem three_test (l : 0<n) :
    value thirds (4*179*n-1)=(!decide (n%3=0)) := by
  rw [by_three]
  by_cases h : n%3=0
  · rw [decide_eq_true h,decide_eq_false (by omega : ¬(4*179*n-1)%3≠2)]
    rfl
  rw [decide_eq_false h,decide_eq_true (by omega : (4*179*n-1)%3≠2)]
  rfl

theorem choice (i : Instr Q) (l : 0<n) :
    result (source n i) true=chosen n i := by
  cases i with
  | halt => exact restored 0
  | decX u v => rw [source,select,returned,two_test l,Bool.not_not,chosen]
  | decY u v => rw [source,select,returned,three_test l,Bool.not_not,chosen]
  | incX u | incY u => rw [source,select,returned,always,chosen];rfl

theorem signal (i : Instr Q) (l : 0<n) (t : Nat) :
    Hit (source n i) true t ↔ t=delay n i := by
  cases i with
  | halt => simp [source,dates,delay]
  | decX u v =>
    rw [source,select,output,two_test l,delay,chosen]
    cases p : decide (n%2=0) <;> simp [scale] <;> omega
  | decY u v =>
    rw [source,select,output,three_test l,delay,chosen]
    cases p : decide (n%3=0) <;> simp [scale] <;> omega
  | incX u | incY u =>
    rw [source,select,output,always,delay]
    simp [scale]
    omega

end Rule30.Two.Expand.Signal
