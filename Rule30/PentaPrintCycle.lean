import Rule30.PentaPrintTap

namespace Rule30.Penta.Print
open HiddenTile.Ivy.Fifo (Word)
open Rule30.Two.Feedback.Five (State Live Held packet act eval compose)
open Watched.Control.Seven.Edge.Sound
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {u v w : Word} {s r a : Digit} {b : Bool} {P Q A B : Tape}

def gate (b : Bool) : Word :=
  if b then [false,false,false,true,true] else [true,true,false,false,false]

def move (r : Digit) : Word :=
  List.replicate (2*r.val) false ++ List.replicate (8-2*r.val) true

theorem gateLength (b : Bool) : (gate b).length=5 := by cases b <;> rfl
theorem moveLength (r : Digit) : (move r).length=8 := by decide +revert +kernel

theorem gateValue (b : Bool) (s : Digit) : eval (gate b) s=s+4 := by
  decide +revert +kernel
theorem moveValue (r s : Digit) : eval (move r) s=s+r := by decide +revert +kernel

theorem gateOut (h : Live x (gate b ++ v) y s) :
    pulse x 0=(b && decide (s=4)) := by
  rw [pulse,initial]
  cases b
  · exact flash (b:=true) (ws:=[true,false,false,false] ++ v) h
  exact flash (b:=false) (ws:=[false,false,true,true] ++ v) h

theorem gateNext (h : Live x (gate b ++ v) y s) :
    Live (stepBy x 5) v y (s+4) := by
  have g := h.execute
  rw [gateLength,gateValue] at g
  exact g

theorem moveNext (h : Live x (move r ++ v) y s) :
    Live (stepBy x 8) v y (s+r) := by
  have g := h.execute
  rw [moveLength,moveValue] at g
  exact g


end Rule30.Penta.Print
