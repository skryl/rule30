import Rule30.PentaPrintRun

namespace Rule30.Penta.Print
open HiddenTile.Ivy.Fifo (Word)
open Rule30.Two.Feedback.Five (State Live Held packet act eval compose)
open Watched.Control.Seven.Edge.Sound
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {u v w : Word} {s r a : Digit} {b : Bool} {P Q A B : Tape}

open RelayGate (board zero pin)

def program (P : Tape) (s : Digit) (A : Tape) := move (s+1) ++ jobs P A
def length (P : Tape) (n : Nat) := 8 + cost P*n
def seed (P : Tape) (s : Digit) (A : Tape) :=
  RelayGate.Mark.physical (program P s A) true
def start (P : Tape) (n : Nat) (x : Row) := board x 196 (length P n) 8

theorem size (P : Tape) (s : Digit) (A : Tape) :
    (program P s A).length=length P A.length := by
  rw [program,List.length_append,moveLength,jobLength];rfl

theorem launch (P : Tape) (s : Digit) (A : Tape) :
    ∃y,Live (start P A.length (seed P s A)) (jobs P A) y s := by
  have h := RelayGate.launch (u:=move (s+1)) (v:=jobs P A)
    (RelayGate.Mark.waiting (program P s A) true) (size P s A)
  have e := RelayGate.Mark.contact (program P s A) true
  rw [size] at e
  rw [moveLength,e,moveValue] at h
  rw [show RelayGate.initial true+(s+1)=s from
    (show ∀q : Digit, RelayGate.initial true+(q+1)=q by decide) s] at h
  exact ⟨_,h⟩


end Rule30.Penta.Print
