import Rule30.PentaRailStages
import Rule30.PentaCM

namespace Rule30.Penta.Rail
open HiddenTile.Ivy.Fifo (Word)
open Rule30.Two.Feedback.Five (State Live Held packet act eval compose)
open Print (stepBy pulse move glyph mask ribbon)
open Watched.Control.Seven.Edge.Sound
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {u v w : Word} {s r a : Digit} {b : Bool} {P Q A B : Tape}

open DoubleRelay.Bobbin

def table : Tape := Five.payload Universal.program
def digits (p : Two.CM.Table) (σ : Two.CM.State) :=
  Five.digits Universal.program
    (Fixed.start (Universal.number (Two.CM.program p) (Two.CM.start p σ)))

/-- This is a reduction to repeated externally reloaded sweeps.
The universal statement does not concern a single Rule 30 orbit. -/
theorem reloaded (p : Two.CM.Table) (σ : Two.CM.State) :
    (∃k,clear table (study table (digits p σ) k)) ↔ Two.CM.Terminates p σ := by
  rw [empties,←Binary.correct]
  exact CM.terminates p σ


end Rule30.Penta.Rail
