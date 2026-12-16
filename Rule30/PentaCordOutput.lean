import Rule30.PentaCordTrace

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

def collect : Nat → Film → List Frame
  | 0,_ => []
  | n+1,f => read f :: collect n (skip f 41)

theorem moved (z : Digit) (s : Digit) (v : Word) :
    skip (symbol (Print.move z++v) s) 8=symbol v (s+z) := by
  have h := shifted s (Print.move z) v
  rw [Print.moveLength,Print.moveValue] at h
  exact h

theorem advanced (b : Bool) (s a : Digit) (v : Word) :
    skip (symbol (Print.glyph b a ++ v) s) 41=symbol v s := by
  have h := shifted s (Print.glyph b a) v
  rw [Print.glyphLength,Print.restored] at h
  exact h

theorem copiedPayload (b : Bool) (s : Digit) (P : Tape) (v : Word) :
    collect P.length (symbol (Print.ribbon b P ++ v) s)=
      (Rail.payload P b s).map Rail.frame := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    rw [show Print.ribbon b (a::P)=Print.glyph b a ++ Print.ribbon b P by rfl,
      List.append_assoc,List.length_cons,collect,printed,advanced,ih]
    rfl

def extract (P : Tape) (f : Film) : List Frame :=
  let g := skip f 41
  let h := skip (skip g 41) 8
  read f :: read g :: read h :: collect P.length (skip (skip h 41) 8)

theorem copiedSlot (s : Digit) (P : Tape) (z : Slot) (v : Word) :
    extract P (symbol (Rail.script P z ++ v) s)=(Rail.children P s z).map Rail.frame := by
  have null (t : Digit) : t+0=t := by decide +revert
  dsimp only [extract]
  simp only [Rail.script,List.append_assoc]
  rw [printed,advanced,printed,advanced,moved,printed,advanced,moved,copiedPayload]
  simp only [null,Rail.children,List.map_cons,Rail.after]

def captures (P : Tape) : Nat → Film → List Frame
  | 0,_ => []
  | n+1,f => extract P f ++ captures P n (skip f (Rail.width P))

theorem copiedAll (P : Tape) (L : List Slot) (s : Digit) :
    captures P L.length (symbol (Rail.commands P L) s)=
      (Rail.descend P s L).map Rail.frame := by
  induction L generalizing s with
  | nil => rfl
  | cons z L ih =>
    rw [List.length_cons,Rail.head,captures,copiedSlot,
      ←Rail.span P z,shifted,Rail.phase,ih,Rail.descend,List.map_append]

end Rule30.Penta.Cord
