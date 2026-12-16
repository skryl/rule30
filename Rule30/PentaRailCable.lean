import Rule30.PentaRailBand

namespace Rule30.Penta.Rail
open HiddenTile.Ivy.Fifo (Word)
open Rule30.Two.Feedback.Five (State Live Held packet act eval compose)
open Print (stepBy pulse move glyph mask ribbon)
open Watched.Control.Seven.Edge.Sound
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {u v w : Word} {s r a : Digit} {b : Bool} {P Q A B : Tape}

abbrev Slot := Option Digit

def frame : Slot → Frame
  | none => Print.low.map dual
  | some a => (Binary.block a).map dual

def pair (x : Frame) (j : Nat) : Pair := x[j]?.getD (false,false)

def repeat5 (p : Pair) : Word :=
  let u := [p.2,p.2,false,p.1,p.1]
  u ++ (u ++ (u ++ (u ++ u)))

def cable (p : Pair) (a : Digit) : Word :=
  move (a+4) ++ (repeat5 p ++ move (1-a))

def plusTwo (p : Pair) : Word := [p.2,p.2,p.2,p.2,true,true,true,true]
def plusOne (p : Pair) : Word := [p.2,p.2,true,true,true,true,true,true]

def layout (P : Tape) (x : Frame) : Word :=
  cable (pair x 0) 0 ++ (cable (pair x 1) 0 ++ (plusTwo (pair x 1) ++
  (cable (pair x 2) 0 ++ (plusOne (pair x 3) ++ P.flatMap (cable (pair x 4))))))


def held (z : Slot) (j : Digit) : Bool := decide (z=some j)
def raiseBy (z : Slot) (j d : Digit) : Digit := if held z j then d else 0
def bumps (z : Slot) : Digit := raiseBy z 1 2
def bump (z : Slot) : Digit := raiseBy z 3 1

def script (P : Tape) (z : Slot) : Word :=
  glyph (held z 0) 0 ++ (glyph (held z 1) 0 ++ (move (bumps z) ++
  (glyph (held z 2) 0 ++ (move (bump z) ++ ribbon (held z 4) P))))

theorem data (z : Slot) (j : Digit) :
    pair (frame z) j.val=dual (held z j) := by cases z <;> decide +revert +kernel

theorem glyph_eq (b : Bool) : cable (dual b)=glyph b := by cases b <;> rfl

theorem wiring (P : Tape) (z : Slot) :
    layout P (frame z)=script P z := by
  have e : plusTwo (pair (frame z) 1)=move (bumps z) ∧
      plusOne (pair (frame z) 3)=move (bump z) := by cases z <;> decide +revert +kernel
  rw [layout,e.1,e.2]
  have h (i : Digit) : cable (pair (frame z) i.val)=glyph (held z i) := by
    rw [data,glyph_eq]
  erw [h 0,h 1,h 2,h 4]
  rfl


end Rule30.Penta.Rail
