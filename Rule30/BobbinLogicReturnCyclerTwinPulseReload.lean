import Rule30.BobbinLogicReturnCyclerTwinPulseScan

/-! Read the next of two live counts using the current rear cursor.
Restore the same cursor-and-train representation with the selected
value and recover any pending continuation, all in five sweeps. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse.Reload
open Action (act below rep)
open HiddenTile.Ivy.Fifo (Word line)
open Drift (Sends)
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

def headPhase (b : Bool) : Digit := if b then 4 else 1
def path (b : Bool) (r : Digit) : Tape := [headPhase b,1,1,1,r]

def token : Tape := [3,3,3,3]

def image (d : Digit) : Tape :=
  ([[1,1,1,2,2,1,1,1,1,3,3,1,1,3,3,0,1,0,0,3,1,2,2,1,1],
   [1,1,1,2,2,2,1,1,1,1,3,3,1,1,3,3,0,1,0,0,3,1,2,1,1],
   [1,1,1,2,2,3,3,3,3,4,0,0,4,0,0,0,3,1,1,1,2,1,2,1],
   [1,1,3,3,1,1,1,3,3,1,0,0,3,1,2,2,2,2,1,1],
   [1,1,1,2,1,1,1,1,3,3,3,3,0,0,0,1,0,0,3,1,2,2,2,1,1]] : List Tape)[d.val]!

def ink (a : Bool) : Tape :=
  if a then [1,1,4,1,3,4,3,1,1,0,0,0,4,1,1,1,0,0,0,3,3,0,0,0,3]
  else [3,3,1,1,1,1,3,3,1,1,1,0,0,0,2,3,2,2,0,3,3,0,0,3,3,0,0,1,0,3,1,1,1]

def push (a : Bool) : Tape :=
  if a then [1,1,1,3,3,3,3,4,0,0,4,1,1,0,0,0,3,3,3,0,0,1,1,1,1,0,0,0,3,3,2,0,3]
  else [1,1,1,1,3,3,1,1,3,3,4,1,4,3,1,3,3,1,0,0,1,2,1,1,1,0,0,0,1,1,1,0,3,3,4,3,1]

theorem copy (b : Bool) (d : Digit) : Sends (path b 1) (image d) (path b 1) [d] := by
  apply Reel.sound
  decide +revert +kernel

theorem mark (b a : Bool) :
    Sends (path b 1) (ink a) (path b 1) (if b=a then token else []) := by
  apply Reel.sound
  decide +revert +kernel

theorem bump (b a : Bool) (r : Digit) :
    Sends (path b r) (push a) (path b (if b=a then r+1 else r)) [] := by
  apply Reel.sound
  decide +revert +kernel

theorem saved (b : Bool) (w : Tape) :
    Sends (path b 1) (w.flatMap image) (path b 1) w := by
  induction w with
  | nil => exact Sends.empty _
  | cons d w ih => exact (copy b d).join ih

theorem printRun (b a : Bool) (n : Nat) :
    Sends (path b 1) (rep (ink a) n) (path b 1) (if b=a then rep token n else []) := by
  induction n with
  | zero =>
    rw [show rep token 0=[] from rfl,ite_self]
    exact Sends.empty _
  | succ n ih =>
    have h := (mark b a).join ih
    cases b <;> cases a <;> exact h

theorem pushRun (b a : Bool) (r : Digit) (n : Nat) :
    Sends (path b r) (rep (push a) n) (path b (if b=a then r+phase n else r)) [] := by
  induction n with
  | zero =>
    rw [show r+phase 0=r by exact (show ∀d : Digit,d+phase 0=d by decide) r,ite_self]
    exact Sends.empty _
  | succ n ih =>
    rw [rep.back,phase.add]
    have h := ih.join (bump b a (if b=a then r+phase n else r))
    rw [List.nil_append] at h
    by_cases e : b=a
    · simp only [e,if_true,show ∀x y : Digit,x+y+1=x+(y+1) by decide] at h ⊢
      exact h
    simp only [e,if_false] at h ⊢
    exact h

abbrev Pair := Bool → Nat
def pulses (x : Pair) := rep (ink false) (x false) ++ rep (ink true) (x true)
def shifts (x : Pair) := rep (push false) (x false) ++ rep (push true) (x true)
def gate (x : Pair) (w : Tape) := w.flatMap image ++ pulses x ++ shifts x

theorem emit (b : Bool) (x : Pair) :
    Sends (path b 1) (pulses x) (path b 1) (rep token (x b)) := by
  have h := (printRun b false (x false)).join (printRun b true (x true))
  cases b <;> simpa [pulses] using h

theorem steer (b : Bool) (x : Pair) :
    Sends (path b 1) (shifts x) (path b (1+phase (x b))) [] := by
  have h := (pushRun b false 1 (x false)).join
    (pushRun b true (if b=false then 1+phase (x false) else 1) (x true))
  cases b <;> simpa [shifts] using h

theorem ready (b : Bool) (x : Pair) (w : Tape) :
    Sends (path b 1) (gate x w) (path b (1+phase (x b))) (w ++ rep token (x b)) := by
  have h := ((saved b w).join (emit b x)).join (steer b x)
  rw [List.append_nil] at h
  exact h

def frame (n : Nat) (w : Tape) : State := ⟨1+phase n,w ++ rep token n⟩
def armed (n : Nat) (b : Bool) := 1+phase n=headPhase b

theorem balance (n : Nat) : send (1+phase n) (rep token n)=⟨1,[]⟩ := by
  have e : rep token n=Drift.shifts (4*n) := by
    rw [←show Reel.ticks 3 (4*n)=Drift.shifts (4*n) from Scan.tickMap 3 _,
      Reel.ticks,rep.mul]
    rfl
  rw [e,Drift.moved]
  have a : phase (4*n)=phase n+phase n+phase n+phase n := by
    rw [show 4*n=n+n+n+n by omega,Drift.phase_sum,Drift.phase_sum,Drift.phase_sum]
  rw [a]
  exact (show ∀d : Digit,State.mk (1+d+(d+d+d+d)) []=⟨1,[]⟩ by decide) _

theorem finish {n : Nat} {b : Bool} (a : armed n b) {w v : Tape} {q : Digit}
    (h : Sends (path b 1) w (path b q) v) :
    turns (frame n w) 5=⟨q,v⟩ := by
  have g : Sends (path b q) (rep token n) [1,1,1,1,q] [] := by
    rw [path,←show 1+phase n=headPhase b from a]
    exact (Sends.row (balance n)).thenRun (Sends.empty [1,1,1,q])
  have j := h.join g
  have k : (1+phase n)::act (w ++ rep token n) (path b 1)=path b 1 ++ [q] := by
    rw [j.1,show 1+phase n=headPhase b from a]
    rfl
  have z := Scale.closes k
  rw [j.2,List.append_nil] at z
  exact z

theorem reload {n : Nat} {b : Bool} (a : armed n b) (x : Pair) (w : Tape) :
    turns (frame n (gate x w)) 5=frame (x b) w := finish a (ready b x w)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Cycler.Twin.Pulse.Reload
