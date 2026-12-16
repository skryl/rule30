import Rule30.PentaCordGate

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

abbrev Script := List Input
def play (x : Row) (w : Script) := w.foldl step x
def value (s : Digit) (w : Script) := w.foldl (fun s q => actOn q s) s
def plain (w : Word) : Script := w.map Input.early

theorem play_append (x : Row) (u v : Script) :
    play x (u++v)=play (play x u) v := List.foldl_append

theorem value_append (s : Digit) (u v : Script) :
    value s (u++v)=value (value s u) v := List.foldl_append

theorem valid (h : Ready x s) (u : Script) :
    Ready (play x u) (value s u) := by
  induction u generalizing x s with
  | nil => exact h
  | cons q w ih => exact ih (driven h q)

theorem standard (w : Word) (s : Digit) : value s (plain w)=Five.eval w s := by
  induction w generalizing s with
  | nil => rfl
  | cons b w ih => exact ih (Five.act b s)

theorem runPlain (h : Ready x s) (w : Word) :
    Ready (play x (plain w)) (Five.eval w s) := by
  rw [←standard]
  exact valid h _

end Rule30.Penta.Cord
