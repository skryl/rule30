import Rule30.PentaPrintLetters

namespace Rule30.Penta.Rail
open HiddenTile.Ivy.Fifo (Word)
open Rule30.Two.Feedback.Five (State Live Held packet act eval compose)
open Print (stepBy pulse move glyph mask ribbon)
open Watched.Control.Seven.Edge.Sound
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {u v w : Word} {s r a : Digit} {b : Bool} {P Q A B : Tape}
open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Routing.Op

private theorem bits (b : Bool) (s : Digit) :
    (Packet.evolve (Plan.Packed.join 1 19 (Five.code b) (packet s)) 7).testBit 12 =
      (!( !b && decide (s=4))) := by decide +revert +kernel

/-- The opposite polarity one tick earlier and one site east. -/
theorem dark {ws : List Bool} (h : Five.Live x (b :: ws) y s) :
    run x 7 0=(!( !b && decide (s=4))) := by
  have g : LeftEq x ((Dense.cmd (Five.code b)).load
      (Dense.load [Five.code false,Five.code false] (Five.load ws y))) := h.base
  obtain ⟨a,_⟩ := readied (Dense.shielded
    (q:=Five.code b) ((show ∀c : Bool, Dense.safe (Five.code c)=true by decide +kernel) b)) g
  have z : Packet.Has x (-19) 19 (Five.code b) := a
  exact (((z.append (m:=8) (b:=packet s) h.data)).after (m:=13) 7 (by decide) 12 (by decide)).symm.trans (bits b s)

end Rule30.Penta.Rail
