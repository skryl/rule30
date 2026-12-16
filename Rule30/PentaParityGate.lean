import Rule30.PentaParityHalt
import Rule30.CompassBellApertureSevenSoundRelayEarly

namespace Rule30.Penta.Parity
open HiddenTile.Ivy.Fifo (Word line table tick takeOne)
set_option Elab.async false
variable {w v u : Word} {t k m n : Nat}

open Watched.Control.Seven.Edge.Sound
open RelayGate
open Rule30.Two.Feedback.Five (packet eval)

/-- Both the extra command and the initial contact are high.
The only variable stream is the input word itself. -/
def board (w : Word) := Fold.code.row (Fold.data w true true)

theorem layout (w : Word) : board w=Fold.cells w true true :=
  Fold.layout ..

theorem bit (w : Word) : Fold.parity w=odd w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [Fold.parity,ih,odd,odd,count]
    cases b
    · simp
    cases h : decide (count w%2=1) <;> simp_all <;> omega

theorem result (w : Word) :
    Shell.At (board w) (Fold.endAt w.length) 0 (!odd w) := by
  have f := Fold.ready w true true
  rw [layout]
  simpa [bit] using f

theorem emitted (w : Word) :
    run (board w) (Fold.endAt w.length) (Fold.feedback w.length)=(!odd w) := by
  rw [layout,Fold.emitted,bit]
  simp

theorem equilibrium (w : Word) (a : w.length%2=1) :
    (alarmBit.eventually (board w) ↔ halts w) ∧
    (Failed (board w) ↔ halts w) := by
  rw [(Shell.verdict (result w)).1,(Shell.verdict (result w)).2,outcome w a]
  simp

end Rule30.Penta.Parity
