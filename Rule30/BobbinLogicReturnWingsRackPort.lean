import Rule30.BobbinLogicReturnWingsRack

/-! One four-sweep read controls both sides of every stored count.
There are only two kinds of entrance and two kinds of exit.
Each gap can print two independent successor words on the same orbit. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack
open Drift (Sends)
open Action (rep)
set_option Elab.async false
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

def align (front : Bool) : Tape := if front then [3,3,3,0,0,0,3,1,1,4,3,2,2,2,2,0,0,3,0,1,1,1,1,0,0,0] else []
def steer (last : Bool) : Tape := if last then [1,1,3,3,3] else [0,0,1,0,0,0,0,3,3,4,0,0,0,0,3,1,1,1,0,3,3,1,1,1,0,0,0,0,3,3,1,0,0,0,3,3]

def packet : Bool → Digit → Tape
  | false, ⟨0,_⟩ => [0,0,1,0,0,0,0,3,3,1,1,1,4,0,0,0,0,3,1,1,1,3,3,1,1,3,3,1,3,3,3,1,1,1]
  | false, ⟨1,_⟩ => [1,0,0,0,0,3,3,1,1,1,4,0,0,0,0,3,1,1,3,3,1,2,1,1,1,1,0,0,0]
  | false, ⟨2,_⟩ => [1,0,0,0,0,3,3,1,1,4,0,0,0,0,3,1,1,3,3,1,0,1,1,0,3,3,1,0,0,0,3,1,1,4,3,3,1,1,1,1,0,0,0]
  | false, ⟨3,_⟩ => [1,0,0,0,0,3,3,1,1,4,0,0,0,0,3,1,1,1,3,3,1,0,0,0,0,3,3,1,1,1,4,0,0,4,1,0,0,0,3,1,1,4,3,3,1,1,1,1,0,0,0]
  | false, _ => [1,0,0,0,0,3,3,1,1,1,4,0,0,0,0,3,1,1,1,1,3,3,1,1,3,3,1,1,1,0,1,1,0,0,0,3,1,1,4,3,3,1,1,1,1,0,0,0]
  | true, ⟨0,_⟩ => [1,1,1,1,4,1,1,1,0,0,0,0,3,3,1,0,0,0,4,3,3,2,0,0,3,0,1,1,1,1,0,0,0]
  | true, ⟨1,_⟩ => [3,1,2,2,2,3,3,1,0,3,2,2,2,0,3,1,1,1,0,0,0,2,1,1,1,1,0,0,0]
  | true, ⟨2,_⟩ => [1,0,0,0,0,3,3,1,4,0,0,0,0,3,1,1,1,0,3,3,1,1,1,0,3,3,1,0,0,0,4,3,3,3,0,0,1,1,1,1,0,0,0]
  | true, ⟨3,_⟩ => [1,0,0,0,0,3,3,1,1,1,0,0,0,3,1,3,3,4,0,0,1,0,0,0,0,3,3,4,3,3,3,1,1,1,1,0,0,0]
  | true, _ => [0,0,1,0,0,0,0,3,3,4,0,0,0,0,3,1,1,1,3,3,1,0,0,0,0,3,3,1,1,1,0,0,0,3,1,3,3,4]

theorem letter (i b : Bool) (d : Digit) :
    Sends (pulse b) (packet i d) (pulse b) (if i=b then [d] else []) := by
  apply Reel.sound
  cases i <;> cases b <;> decide +revert +kernel

theorem deliver (i b : Bool) (w : Tape) :
    Sends (pulse b) (w.flatMap (packet i)) (pulse b) (if i=b then w else []) := by
  induction w with
  | nil => simpa using Sends.empty (pulse b)
  | cons d w ih =>
    have e := (letter i b d).join ih
    by_cases h : i=b <;> simpa [h] using e

def output (last : Bool) := if last then point else lane

theorem entry (front b : Bool) : Sends (signal front b) (align front) (pulse b) [] := by
  apply Reel.sound
  cases front <;> cases b <;> decide +kernel

theorem exitStep (last b : Bool) : Sends (pulse b) (steer last) (output last b) [] := by
  apply Reel.sound
  cases last <;> cases b <;> decide +kernel

def bank (front last : Bool) (f : Bool → Tape) :=
  align front ++ (f false).flatMap (packet false) ++ (f true).flatMap (packet true) ++ steer last

theorem selected (front last b : Bool) (f : Bool → Tape) :
    Sends (signal front b) (bank front last f) (output last b) (f b) := by
  have h := (((entry front b).join (deliver false b (f false))).join
    (deliver true b (f true))).join (exitStep last b)
  cases b <;> simpa [bank] using h

def terminal (k : Nat) : Tape := rep exit k ++ [2,2,4,2,0,3,0]
def target (k : Nat) (last : Bool) := if last then terminal k else middle k
def final (last b : Bool) (q : Digit) := if last then (drain b).tail ++ [q] else wash b
def boundary (k : Nat) (b : Bool) (q : Digit) :=
  terminal k ++ (point b ++ final true b q)

theorem widths (k : Nat) (front last : Bool) :
    (origin front k).length=(target k last).length := by
  have g : (rep L (k+1)).length=6*(k+1) := by
    rw [←(writers (k+1) 0).1.1,Action.length,(duration _).1]
  cases front <;> cases last <;>
    simp only [origin,target,home,middle,terminal,if_false,if_true,Bool.false_eq_true,
      List.length_append,List.length_cons,List.length_nil,(duration (k+1)).1,(duration k).2,g] <;>
    omega

def controller (k : Nat) (front last : Bool) (f : Bool → State) :=
  Drift.convert (origin front k) (target k last)
    (bank front last fun b =>
      Drift.convert (rest front b) (final last b (f b).write) (f b).ones)

theorem works (k : Nat) (front last b : Bool) (f : Bool → State) :
    Sends (port k front b) (controller k front last f)
      (target k last ++ (output last b ++ final last b (f b).write)) (f b).ones := by
  have q := selected front last b (fun i =>
    Drift.convert (rest front i) (final last i (f i).write) (f i).ones)
  have h := q.thenRun (Drift.realizes (rest front b) (final last b (f b).write) (f b).ones
    (by cases front <;> cases last <;> cases b <;> rfl))
  exact (Drift.realizes _ _ _ (widths k front last)).thenRun h

def gap (k : Nat) (front : Bool) (f : Bool → Tape) :=
  controller k front false fun b => ⟨0,f b⟩

def stop (k : Nat) (front : Bool) := controller k front true

theorem gapWorks (k : Nat) (front b : Bool) (f : Bool → Tape) :
    Sends (port k front b) (gap k front f) (inside k b) (f b) :=
  works k front false b (fun i => ⟨0,f i⟩)

theorem stopWorks (k : Nat) (front b : Bool) (f : Bool → State) :
    Sends (port k front b) (stop k front f) (boundary k b (f b).write) (f b).ones :=
  works k front true b f

theorem rotate (k : Nat) (b : Bool) (q : Digit) :
    1::boundary k b q=start k b ++ [q] := by
  rw [boundary,terminal,←List.cons_append,←List.cons_append,closes]
  rw [start,field,home,Action.rep.back]
  simp only [List.append_assoc]
  exact congrArg (fun s => rep H k ++ s) (by cases b <;> rfl)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Wings.Rack
