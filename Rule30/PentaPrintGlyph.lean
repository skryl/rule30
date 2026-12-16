import Rule30.PentaPrintCycle

namespace Rule30.Penta.Print
open HiddenTile.Ivy.Fifo (Word)
open Rule30.Two.Feedback.Five (State Live Held packet act eval compose)
open Watched.Control.Seven.Edge.Sound
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {u v w : Word} {s r a : Digit} {b : Bool} {P Q A B : Tape}

def row5 (b : Bool) := gate b ++ (gate b ++ (gate b ++ (gate b ++ gate b)))

def window (x : Row) (i : Nat) : Word :=
  [pulse x i,pulse x (i+5),pulse x (i+10),pulse x (i+15),pulse x (i+20)]

def low : Word := [false,false,false,false,false]

def mask (b : Bool) (j : Digit) := if b then Binary.block j else low

theorem slots (b : Bool) : (row5 b).length=25 := by simp [row5,gateLength]

theorem rowOut (h : Live x (row5 b ++ v) y s) : window x 0=mask b (s+1) := by
  simp only [row5,List.append_assoc] at h
  have h1 := gateNext h
  have h2 := gateNext h1
  have h3 := gateNext h2
  have h4 := gateNext h3
  have p := (gateOut h1)
  have q := (gateOut h2)
  have r := (gateOut h3)
  have t := (gateOut h4)
  simp only [←shifted,Nat.add_zero] at p q r t
  rw [window,gateOut h,p,q,r,t]
  exact (show ∀s : Digit,∀b : Bool,
    [(b && decide (s=4)),(b && decide (s+4=4)),(b && decide (s+4+4=4)),
     (b && decide (s+4+4+4=4)),(b && decide (s+4+4+4+4=4))]=mask b (s+1)
    by decide +kernel) s b

theorem rotation (s : Digit) (b : Bool) : eval (row5 b) s=s := by
  simp only [row5,compose,gateValue]
  exact (show ∀r : Digit, r+4+4+4+4+4=r by decide) s


end Rule30.Penta.Print
