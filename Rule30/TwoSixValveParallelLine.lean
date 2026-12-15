import Rule30.TwoSixValveParallel

/-!
Three latches per stage suffice for a nearest-neighbor divider.
Carry travels up the line. Readiness travels down. Only stage
zero receives the current observation, which is never broadcast.
-/
namespace Rule30.Two.Six.Valve.Learn.Parallel
open Arithmetic (Tape)

structure Cell where
  digit : Bool
  up : Bool
  down : Bool

abbrev Line := Nat → Cell

def off : Cell := ⟨false,false,false⟩

def ready (s : Line) (k i : Nat) := if i<k then (s i).down else true

def feed (s : Line) (e : Bool) (i : Nat) := if i=0 then e else (s (i-1)).up

def gate (x up down : Bool) : Cell :=
  ⟨x ^^ up,x && up,(x ^^ up) && down⟩

def step (k : Nat) (s : Line) (e : Bool) : Line := fun i =>
  if i<k then gate (s i).digit (feed s e i) (ready s k (i+1)) else off

def answer (k : Nat) (s : Line) (e : Bool) :=
  e && (if k=0 then true else (s 0).digit && ready s k 1)

def line (x : Tape) (k : Nat) : Nat → Line
  | 0 => fun _ => off
  | t+1 => step k (line x k t) (x t)

/-- Only i=0 needs access to the current external event. -/
theorem local_step {s r : Line} {e f : Bool} {k i : Nat}
    (same : s i=r i) (low : 0<i → s (i-1)=r (i-1)) (high : s (i+1)=r (i+1))
    (root : i=0 → e=f) : step k s e i=step k r f i := by
  have l : feed s e i=feed r f i := by
    by_cases t : i=0
    · simp only [feed,if_pos t,root t]
    simp only [feed,if_neg t,low (by omega)]
  simp only [step,same,l,ready,high]

theorem local_answer {s r : Line} (k : Nat) (e : Bool)
    (same : s 0=r 0) (high : s 1=r 1) : answer k s e=answer k r e := by
  simp only [answer,same,ready,high]

theorem finite (x : Tape) (k t i : Nat) (l : k≤i) : line x k t i=off := by
  cases t with
  | zero => rfl
  | succ t => simp only [line,step,if_neg (Nat.not_lt_of_ge l)]

def incoming (x : Tape) (t i : Nat) :=
  if i≤t then x (t-i) && decide (2^i ∣ count x (t-i)+1) else false

theorem timing (x : Tape) (t i : Nat) :
    let m := count x (t-i)
    ((m.testBit i ^^ incoming x t i)=(count x (t+1-i)).testBit i) ∧
    ((m.testBit i && incoming x t i)=incoming x (t+1) (i+1)) := by
  by_cases l : i≤t
  · simp only [incoming,if_pos l,if_pos (Nat.succ_le_succ l),Nat.succ_sub_succ,
      show t+1-i=t-i+1 by omega,count]
    cases e : x (t-i) with
    | false => simp
    | true => simp only [Bool.true_and,Bool.toNat_true];exact half_adder i _
  simp [incoming,l,show ¬i+1≤t+1 by omega,show t-i=0 by omega,show t+1-i=0 by omega]

theorem digits (x : Tape) (k t i : Nat) (b : i<k) :
    (line x k t i).digit=(count x (t-i)).testBit i ∧
    feed (line x k t) (x t) i=incoming x t i := by
  induction t generalizing i with
  | zero =>
    cases i with
    | zero => simp [line,off,count,feed,incoming]
    | succ i => simp [line,off,count,feed,incoming]
  | succ t ih =>
    constructor
    · obtain ⟨d,u⟩ := ih i b
      simp only [line,step,if_pos b,gate,d,u]
      exact (timing x t i).1
    cases i with
    | zero => simp [feed,incoming]
    | succ i =>
      have l : i<k := by omega
      obtain ⟨d,u⟩ := ih i l
      simp only [feed,if_neg (Nat.succ_ne_zero i),Nat.add_sub_cancel]
      change (step k (line x k t) (x t) i).up=_
      simp only [step,if_pos l,gate,d,u]
      exact (timing x t i).2

end Rule30.Two.Six.Valve.Learn.Parallel
