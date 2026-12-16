import Rule30.PentaPrintWrite

namespace Rule30.Penta.Print
open HiddenTile.Ivy.Fifo (Word)
open Rule30.Two.Feedback.Five (State Live Held packet act eval compose)
open Watched.Control.Seven.Edge.Sound
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {u v w : Word} {s r a : Digit} {b : Bool} {P Q A B : Tape}

def decode (w : Word) := (List.finRange 5).filter fun r => decide (w=Binary.block r)

theorem decodeMask (b : Bool) (a : Digit) :
    decode (mask b a)=(if b then [a] else []) := by decide +revert +kernel

def ribbon (b : Bool) (P : Tape) := P.flatMap (glyph b)

def read (x : Row) : Nat → Tape
  | 0 => []
  | n+1 => decode (window x 8) ++ read (stepBy x 41) n

theorem ribbonLength (b : Bool) (P : Tape) :
    (ribbon b P).length=41*P.length := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    change (glyph b a ++ ribbon b P).length=_
    rw [List.length_append,glyphLength,ih,List.length_cons,Nat.mul_succ];omega

theorem stable (b : Bool) (s : Digit) (P : Tape) : eval (ribbon b P) s=s := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    change eval (glyph b a ++ ribbon b P) s=_
    rw [compose,restored,ih]

theorem ribbonOut (h : Live x (ribbon b P ++ v) y s) :
    read x P.length=if b then P.map (s+·) else [] := by
  induction P generalizing x with
  | nil => simp [read]
  | cons a P ih =>
    change Live x ((glyph b a ++ ribbon b P)++v) y s at h
    rw [List.append_assoc] at h
    rw [List.length_cons,read,printed h,decodeMask,ih (unlock h)]
    cases b <;> rfl


end Rule30.Penta.Print
