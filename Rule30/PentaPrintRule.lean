import Rule30.PentaPrintInput

namespace Rule30.Penta.Print
open HiddenTile.Ivy.Fifo (Word)
open Rule30.Two.Feedback.Five (State Live Held packet act eval compose)
open Watched.Control.Seven.Edge.Sound
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {u v w : Word} {s r a : Digit} {b : Bool} {P Q A B : Tape}

def body (P : Tape) (r : Digit) :=
  glyph (decide (r.val<3)) 0 ++ (ribbon (decide (r=4)) P ++ move (next 0 r))

def job (P : Tape) (r : Digit) := tags r ++ body P r

def cost (P : Tape) := 64+41*P.length

theorem price (P : Tape) (r : Digit) : (job P r).length=cost P := by
  simp [job,body,tagLength,glyphLength,ribbonLength,moveLength,cost];omega

theorem value (P : Tape) (r s : Digit) : eval (job P r) s=next s r := by
  rw [job,body,compose,tagValue,compose,restored,compose,stable,moveValue]
  exact (show ∀p r : Digit,p+next 0 r=next p r by decide) s r

def output (x : Row) (P : Tape) := read (stepBy x 15) (P.length+1)

theorem placed (h : Live x (job P r ++ v) y s) : output x P=put P s r := by
  rw [job,List.append_assoc] at h
  have e := h.execute
  rw [tagLength,tagValue] at e
  change Live (stepBy x 15) (body P r ++ v) y s at e
  rw [body,List.append_assoc,List.append_assoc] at e
  rw [output,read,printed e,decodeMask,ribbonOut (unlock e)]
  rcases r with ⟨_|_|_|_|_|n,l⟩ <;> simp [put]
  all_goals omega


end Rule30.Penta.Print
