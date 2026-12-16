import Rule30.PentaPrintGeneration

namespace Rule30.Penta.Print
open HiddenTile.Ivy.Fifo (Word)
open Rule30.Two.Feedback.Five (State Live Held packet act eval compose)
open Watched.Control.Seven.Edge.Sound
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {u v w : Word} {s r a : Digit} {b : Bool} {P Q A B : Tape}

/-- The exact five voltages at every slot, including unused slots. -/
def slotsFor (P : Tape) (s r : Digit) : List Word :=
  mask (decide (r.val<3)) s :: P.map (fun a => mask (decide (r=4)) (s+a))

def capture (x : Row) : Nat → List Word
  | 0 => []
  | n+1 => window x 8 :: capture (stepBy x 41) n

theorem captureRibbon (h : Live x (ribbon b P ++ v) y s) :
    capture x P.length=P.map (fun a => mask b (s+a)) := by
  induction P generalizing x with
  | nil => rfl
  | cons a P ih =>
    change Live x ((glyph b a ++ ribbon b P)++v) y s at h
    rw [List.append_assoc] at h
    rw [List.length_cons,capture,printed h,ih (unlock h)]
    rfl

theorem raw (h : Live x (job P r ++ v) y s) :
    capture (stepBy x 15) (P.length+1)=slotsFor P s r := by
  rw [job,List.append_assoc] at h
  have e := h.execute
  rw [tagLength,tagValue] at e
  change Live (stepBy x 15) (body P r ++ v) y s at e
  rw [body,List.append_assoc,List.append_assoc] at e
  rw [capture,printed e,captureRibbon (unlock e),slotsFor,show s+0=s from (show ∀s : Digit,s+0=s by decide) s]


end Rule30.Penta.Print
