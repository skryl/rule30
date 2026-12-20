import Rule30.TrackSpoolSpindleAxleDialMeterFoldParityBorrowProgram

/-!
The actual eight-phase source and one physical mod-four receiver.
Closing a signed list requests activation independent of its last
live payload, without revisiting any operand on that list.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Parity.Borrow.Fixed
open DoubleRelay.Bobbin
open Watch.Four.Rail.Fifo.Compact
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500
set_option Elab.async false

def board (x : Nat) (u : ListOf) :=
  build Track.Fixed.P (Forecast.word x) Tap.Fixed.mask Tap.Fixed.pin u

variable {u : ListOf}

theorem first (x : Nat) (s : safe u) :
    Full Track.Fixed.P (Forecast.word x) Tap.Fixed.mask Tap.Fixed.pin u ∧
      (Tap.Fixed.stepBit x 0=true ↔
        (Track.step Forecast.control (Forecast.initial x))[0]?=some Forecast.finalLetter) := by
  let v := Track.Fixed.start x
  have l := Weave.Counter.Small.present v
  have g := (Weave.Counter.Small.correct Universal.program v).1 0 l
  have f := Forecast.load Forecast.alphabet Forecast.control l
  have a := Borrow.source Forecast.alphabet Forecast.control (Weave.Counter.Small.nonempty _)
    g f Tap.Fixed.mask Forecast.finalLetter s
  dsimp only at a
  rw [show Forecast.address Forecast.alphabet Forecast.finalLetter=Tap.Fixed.pin
    from Forecast.position] at a
  exact a

theorem active (x : Nat) (s : safe u) :
    ∃T,Runs (board x (close u)) T (close u) (Tap.Fixed.stepBit x 0) := by
  have a : safe (close u) := fun b => by rw [(closed u b).1]; exact s b
  exact ⟨_,(first x a).1.2.2.2.2⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Parity.Borrow.Fixed
