import Rule30.PentaRailCable

namespace Rule30.Penta.Rail
open HiddenTile.Ivy.Fifo (Word)
open Rule30.Two.Feedback.Five (State Live Held packet act eval compose)
open Print (stepBy pulse move glyph mask ribbon)
open Watched.Control.Seven.Edge.Sound
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {u v w : Word} {s r a : Digit} {b : Bool} {P Q A B : Tape}

variable {z : Slot}

def width (P : Tape) := 139+41*P.length
def after (s : Digit) (z : Slot) := s+bumps z+bump z

def child (b : Bool) (r : Digit) : Slot := if b then some r else none
def payload (P : Tape) (b : Bool) (s : Digit) := P.map (fun a => child b (s+a))

def children (P : Tape) (s : Digit) (z : Slot) : List Slot :=
  child (held z 0) s :: child (held z 1) s :: child (held z 2) (s+bumps z) ::
    payload P (held z 4) (after s z)

theorem span (P : Tape) (z : Slot) : (script P z).length=width P := by
  simp [script,Print.glyphLength,Print.moveLength,Print.ribbonLength,width]
  omega

theorem phase (P : Tape) (z : Slot) (s : Digit) :
    eval (script P z) s=after s z := by
  simp only [script,compose,Print.restored,Print.moveValue,Print.stable,after]


theorem count (P : Tape) (s : Digit) (z : Slot) :
    (children P s z).length=P.length+3 := by simp [children,payload]

theorem written (h : Live x (script P z ++ v) y s) :
    Live (stepBy x (width P)) v y (after s z) := by
  have e := h.execute
  rw [span,phase] at e
  exact e

def capture (x : Row) : Nat → List Frame
  | 0 => []
  | n+1 => band x 8 :: capture (stepBy x 41) n

theorem child_frame (b : Bool) (s : Digit) : (mask b s).map dual=frame (child b s) := by
  cases b <;> rfl

theorem captured (h : Live x (ribbon b P ++ v) y s) :
    capture x P.length=(payload P b s).map frame := by
  induction P generalizing x with
  | nil => rfl
  | cons a P ih =>
    change Live x ((glyph b a ++ ribbon b P)++v) y s at h
    rw [List.append_assoc] at h
    rw [List.length_cons,capture,emitted h,child_frame,ih (Print.unlock h)]
    rfl


end Rule30.Penta.Rail
