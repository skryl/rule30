import Rule30.TrackSpoolSpindleAxleDialMeterFoldProgram

/-!
A concrete eight-phase source feeds one of two physical endpoints.
They realize timing transfer into a 24-ray inverter or into an
arbitrary second signed command list.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Fixed
open DoubleRelay.Bobbin
open Watch.Four.Rail.Fifo.Compact
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500
set_option Elab.async false

def board (x : Nat) (u : ListOf) (d : End) :=
  build Track.Fixed.P (Forecast.word x) Tap.Fixed.mask Tap.Fixed.pin u d

variable {u : ListOf}

theorem first (x : Nat) (s : safe u) (d : End) :
    Full Track.Fixed.P (Forecast.word x) Tap.Fixed.mask Tap.Fixed.pin u d ∧
      (Tap.Fixed.stepBit x 0=true ↔
        (Track.step Forecast.control (Forecast.initial x))[0]?=some Forecast.finalLetter) := by
  let v := Track.Fixed.start x
  have l := Weave.Counter.Small.present v
  have g := (Weave.Counter.Small.correct Universal.program v).1 0 l
  have f := Forecast.load Forecast.alphabet Forecast.control l
  have a := Fold.source Forecast.alphabet Forecast.control (Weave.Counter.Small.nonempty _)
    g f Tap.Fixed.mask Forecast.finalLetter s d
  dsimp only at a
  rw [show Forecast.address Forecast.alphabet Forecast.finalLetter=Tap.Fixed.pin
    from Forecast.position] at a
  exact a

theorem signed (x : Nat) (s : safe u) (v : ListOf) :
    ∃T,Drive.Both (board x u (.second v)) T u v (Tap.Fixed.stepBit x 0) :=
  ⟨_,(first x s (.second v)).1.2.2.2.2⟩

theorem wheel (x : Nat) (s : safe u) :
    ∃T,Drive.Wheel.Runs (board x u .inverter) T u (Tap.Fixed.stepBit x 0) :=
  ⟨_,(first x s .inverter).1.2.2.2.2⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Fixed
