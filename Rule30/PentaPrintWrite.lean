import Rule30.PentaPrintGlyph

namespace Rule30.Penta.Print
open HiddenTile.Ivy.Fifo (Word)
open Rule30.Two.Feedback.Five (State Live Held packet act eval compose)
open Watched.Control.Seven.Edge.Sound
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {u v w : Word} {s r a : Digit} {b : Bool} {P Q A B : Tape}

def glyph (b : Bool) (a : Digit) : Word :=
  move (a+4) ++ (row5 b ++ move (1-a))

theorem glyphLength (b : Bool) (a : Digit) : (glyph b a).length=41 := by
  simp [glyph,moveLength,slots]

theorem restored (b : Bool) (a s : Digit) : eval (glyph b a) s=s := by
  rw [glyph,compose,compose,moveValue,rotation,moveValue]
  exact (show ∀p q : Digit, p+(q+4)+(1-q)=p by decide) s a

theorem unlock (h : Live x (glyph b a ++ v) y s) : Live (stepBy x 41) v y s := by
  have e := h.execute
  rw [glyphLength,restored] at e
  exact e

theorem window_shift (x : Row) (n i : Nat) : window x (n+i)=window (stepBy x n) i := by
  simp only [window,Nat.add_assoc,shifted x n]

theorem printed (h : Live x (glyph b a ++ v) y s) :
    window x 8=mask b (s+a) := by
  rw [glyph,List.append_assoc,List.append_assoc] at h
  have e := rowOut (moveNext h)
  rw [show s+(a+4)+1=s+a by exact (show ∀p q : Digit, p+(q+4)+1=p+q by decide) s a] at e
  exact (window_shift x 8 0).trans e


end Rule30.Penta.Print
