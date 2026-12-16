import Rule30.PentaCordSequence

namespace Rule30.Penta.Cord
open Rule30.Two.Feedback
open Rule30.Two.Feedback.Five (Held Live packet load act eval)
open Five.Dwell (profile)
open HiddenTile.Ivy.Fifo (Word)
open Rail (Pair Frame Slot frame pair remove)
open Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {s t : Digit} {b c : Bool} {u v : Word}
variable {P : Tape} {L : List Slot}

open Input

def reset : Script := [late true,early true,late true,early false]
def start : Script := reset++[early false]
def test (p : Pair) : Script := [late p.1,early true,late true]
def scan (D : List Frame) : Script := D.flatMap (fun w => w.flatMap test)

def state (b : Bool) : Digit := if b then 2 else 3

theorem clean (s : Digit) : value s reset=0 := by decide +revert +kernel
theorem fresh (s : Digit) : value s start=state false := by decide +revert +kernel

theorem joined (b c : Bool) :
    value (state b) (test (Rail.dual c))=state (b || c) := by decide +revert +kernel

theorem slot (b : Bool) (z : Slot) :
    value (state b) ((Rail.frame z).flatMap test)=state (b || z.isSome) := by
  cases z <;> decide +revert +kernel

theorem allSlots (b : Bool) (L : List Slot) :
    value (state b) (scan (L.map Rail.frame))=state (b || !(Rail.remove L).isEmpty) := by
  induction L generalizing b with
  | nil => simp [scan,value,Rail.remove]
  | cons z L ih =>
    rw [List.map_cons,scan,List.flatMap_cons,value_append,slot]
    rw [←scan,ih]
    cases z <;> cases b <;> simp [Rail.remove]

def inspect (x : Row) (D : List Frame) :=
  play x (start ++ (scan D ++ [early false,early false]))

def alarm (x : Row) (D : List Frame) := run (inspect x D) 8 (-1)

theorem checked (h : Ready x s) (L : List Slot) :
    alarm x (L.map Rail.frame)=true ↔ Rail.remove L=[] := by
  have a := valid h (start ++ (scan (L.map Rail.frame) ++ [early false,early false]))
  rw [value_append,value_append,fresh,allSlots,Bool.false_or] at a
  have b := Print.flash (zero a)
  unfold alarm inspect
  rw [b]
  cases e : Rail.remove L with
  | nil => decide
  | cons r v =>
    rw [List.isEmpty_cons]
    simp only [reduceCtorEq]
    decide

end Rule30.Penta.Cord
