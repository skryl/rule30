import Rule30.BobbinLogicTailMirrorLatchCounter

/-! Every future command is present from the start as a pair of
literal markers. Only the gap words depend on when it is due.
The waiting trajectory restores both register values each round. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Latch.Counter
open Drift (Sends convert realizes flat)
open Action (rep)
set_option Elab.async false
set_option maxRecDepth 12000

def waitIn : Tape := rep clock 5 ++ [4,0,2,0,3]
def waitOut : Tape := rep next 5 ++ [4,0,2,3,4]
def history (b : Bool) := quiet++path b

theorem waitBit (b : Bool) : Sends waitIn (cell b) waitOut (cell b) := by
  apply Reel.sound
  cases b <;> decide +kernel

theorem waiting (n : Nat) (b : Bool) :
    Sends (rep waitIn n) (cell b) (rep waitOut n) (cell b) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => exact (waitBit b).thenRun ih

theorem widths (n : Nat) : (rep waitIn n).length=20*n ∧ (rep waitOut n).length=20*n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [rep,rep,List.length_append,List.length_append,ih.1,ih.2,
        show waitIn.length=20 by rfl,show waitOut.length=20 by rfl]
    omega

def pad (n : Nat) := flat (20*n)
def lead := convert (flat 8) before []
def trail := convert after (flat 8) []

def nw (n : Nat) := convert (pad n++flat 12) (rep waitIn n++leftIn) lead
def sw (n : Nat) := convert (rep waitOut n++leftOut) (pad n++quiet) west
def ne (n : Nat) := convert (pad n++quiet) (rep waitIn n++rightIn) east
def se (n : Nat) := convert (rep waitOut n++rightOut) (pad n++flat 12) trail

def left (n : Nat) (b : Bool) := nw n++cell b++sw n
def right (n : Nat) (b : Bool) := ne n++cell b++se n

theorem padSize (n : Nat) : (pad n).length=20*n := List.length_replicate ..
theorem padSucc (n : Nat) : pad (n+1)=pad n++(flat 12++flat 8) := by
  rw [pad,pad,Nat.mul_succ,Drift.flat.add]
  rfl

theorem leftRead (n : Nat) (b : Bool) :
    Sends (pad n++flat 12) (left n b) (pad n++quiet) (lead++rail (!b)++west) := by
  have s : (pad n++flat 12).length=(rep waitIn n++leftIn).length := by
    rw [List.length_append,List.length_append,padSize,(widths n).1];rfl
  have t : (rep waitOut n++leftOut).length=(pad n++quiet).length := by
    rw [List.length_append,List.length_append,padSize,(widths n).2];rfl
  exact ((realizes _ _ lead s).join ((waiting n b).thenRun (leftBit b))).join (realizes _ _ west t)

theorem rightRead (n : Nat) (b : Bool) :
    Sends (pad n++quiet) (right n b) (pad n++flat 12) (east++rail b++trail) := by
  have s : (pad n++quiet).length=(rep waitIn n++rightIn).length := by
    rw [List.length_append,List.length_append,padSize,(widths n).1];rfl
  have t : (rep waitOut n++rightOut).length=(pad n++flat 12).length := by
    rw [List.length_append,List.length_append,padSize,(widths n).2];rfl
  exact ((realizes _ _ east s).join ((waiting n b).thenRun (rightBit b))).join (realizes _ _ trail t)

theorem leftCommand (n : Nat) (b : Bool) :
    Sends (pad (n+1)) (left n b) (pad n++history b) [] := by
  have h := (realizes (flat 8) before [] rfl).join (enter b)
  rw [←List.append_assoc] at h
  rw [padSucc,history,←List.append_assoc,←List.append_assoc]
  exact (leftRead n b).thenRun h

theorem rightCommand (n : Nat) (b : Bool) :
    Sends (pad n++history b) (right n b) (pad (n+1)) [] := by
  have h := (exit b).join (realizes after (flat 8) [] rfl)
  rw [padSucc,history,←List.append_assoc,←List.append_assoc]
  exact (rightRead n b).thenRun h

theorem count (b : Bool) (n : Nat) :
    Sends (history b) (register n) (history b) (register (plus b n)) :=
  (keep n).thenRun (increment b n)

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Tail.Mirror.Latch.Counter
