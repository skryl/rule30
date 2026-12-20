import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatProgram

/-!
The concrete eight-phase source drives the recurring counter.
Any safe tape can be closed to force a low terminal marker.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Fixed
open DoubleRelay.Bobbin
open Parity.Borrow (close closed)
open Watch.Four.Rail.Fifo.Compact
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500
set_option Elab.async false

def board (x : Nat) (u : ListOf) (d : Pair) :=
  build Track.Fixed.P (Forecast.word x) Tap.Fixed.mask Tap.Fixed.pin u d

variable {u : ListOf}

theorem first (x : Nat) (s : safe u) (d : Pair) :
    Full Track.Fixed.P (Forecast.word x) Tap.Fixed.mask Tap.Fixed.pin u d ∧
      (Tap.Fixed.stepBit x 0=true ↔
        (Track.step Forecast.control (Forecast.initial x))[0]?=some Forecast.finalLetter) := by
  let v := Track.Fixed.start x
  have l := Weave.Counter.Small.present v
  have g := (Weave.Counter.Small.correct Universal.program v).1 0 l
  have f := Forecast.load Forecast.alphabet Forecast.control l
  have a := Beat.source Forecast.alphabet Forecast.control (Weave.Counter.Small.nonempty _)
    g f Tap.Fixed.mask Forecast.finalLetter s d
  dsimp only at a
  rw [show Forecast.address Forecast.alphabet Forecast.finalLetter=Tap.Fixed.pin
    from Forecast.position] at a
  exact a

theorem active (x : Nat) (s : safe u) (d : Pair) :
    ∃T,Runs (board x (close u) d) T (close u) (Tap.Fixed.stepBit x 0) d := by
  have a : safe (close u) := fun b => by rw [(closed u b).1]; exact s b
  exact ⟨_,(first x a d).1.2.2.2.2⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Fixed
