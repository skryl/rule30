import Rule30.PentaRailTap

namespace Rule30.Penta.Rail
open HiddenTile.Ivy.Fifo (Word)
open Rule30.Two.Feedback.Five (State Live Held packet act eval compose)
open Print (stepBy pulse move glyph mask ribbon)
open Watched.Control.Seven.Edge.Sound
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {u v w : Word} {s r a : Digit} {b : Bool} {P Q A B : Tape}

abbrev Pair := Bool × Bool
abbrev Frame := List Pair

def dual (b : Bool) : Pair := (b,!b)
def tap (x : Row) (j : Nat) : Pair := (pulse x j,run (stepBy x j) 7 0)
def band (x : Row) (j : Nat) : Frame :=
  [tap x j,tap x (j+5),tap x (j+10),tap x (j+15),tap x (j+20)]

theorem wire (h : Live x (Print.gate b ++ v) y s) :
    tap x 0=dual (pulse x 0) := by
  rw [tap,dual,pulse,Print.initial]
  suffices e : run x 7 0=(!(run x 8 (-1))) by rw [e]
  cases b
  · have g : Live x (true::[true,false,false,false]++v) y s := h
    rw [List.cons_append] at g
    rw [dark g,Print.flash g]
  have g : Live x (false::[false,false,true,true]++v) y s := h
  rw [List.cons_append] at g
  rw [dark g,Print.flash g]

theorem add (x : Row) (i j : Nat) : tap x (i+j)=tap (stepBy x i) j := by
  rw [tap,Print.shifted,Print.split];rfl

theorem band_add (x : Row) (i j : Nat) :
    band x (i+j)=band (stepBy x i) j := by
  simp only [band,Nat.add_assoc,add x i]


end Rule30.Penta.Rail
