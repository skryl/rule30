import Rule30.PentaBinary
import Rule30.CompassBellApertureSevenSoundRelayMark
import Rule30.CompassBellApertureSevenSoundRelayLaunch

namespace Rule30.Penta.Print
open HiddenTile.Ivy.Fifo (Word)
open Rule30.Two.Feedback.Five (State Live Held packet act eval compose)
open Watched.Control.Seven.Edge.Sound
set_option Elab.async false
set_option maxRecDepth 4096
variable {x y : Row} {u v w : Word} {s r a : Digit} {b : Bool} {P Q A B : Tape}

open Rule30.Two.Feedback Rule30.Two.Feedback.Control
open Routing.Op

private theorem bits (b : Bool) (s : Digit) :
    (Packet.evolve (Plan.Packed.join 1 19 (Five.code b) (packet s)) 8).testBit 10 =
      (!b && decide (s=4)) := by decide +revert +kernel

/-- Eight ticks after reading a command, the very same column
carries a phase comparison gated by that command. -/
theorem flash {ws : List Bool} (h : Five.Live x (b :: ws) y s) :
    run x 8 (-1)=(!b && decide (s=4)) := by
  have g : LeftEq x ((Dense.cmd (Five.code b)).load
      (Dense.load [Five.code false,Five.code false] (Five.load ws y))) := h.base
  obtain ⟨a,_⟩ := readied (Dense.shielded
    (q:=Five.code b) ((show ∀c : Bool, Dense.safe (Five.code c)=true by decide +kernel) b)) g
  have z : Packet.Has x (-19) 19 (Five.code b) := a
  exact (((z.append (m:=8) (b:=packet s) h.data)).after (m:=11) 8 (by decide) 10 (by decide)).symm.trans (bits b s)



def stepBy (x : Row) (i : Nat) := Recurrent.frame x (3*i)
def pulse (x : Row) (i : Nat) := run (stepBy x i) 8 (-1)

theorem split (x : Row) (i j : Nat) :
    stepBy x (i+j)=stepBy (stepBy x i) j := by
  rw [stepBy,Nat.mul_add,Recurrent.frame_add]
  rfl

theorem initial (x : Row) : stepBy x 0=x := Recurrent.frame_zero x

theorem shifted (x : Row) (i j : Nat) :
    pulse x (i+j)=pulse (stepBy x i) j := by rw [pulse,split];rfl

theorem physical (x : Row) (i : Nat) :
    pulse x i=run x (39*i+8) (-1-18*↑i) := by
  unfold pulse stepBy Recurrent.frame
  rw [Recurrent.translate,←run_add]
  congr 1 <;> omega


end Rule30.Penta.Print
