import Rule30.TrackSpoolSpindleAxleDialMeterProgram

/-!
Start the signed time register from a genuine generated bit of the
concrete universal source. One eight-phase command is projected.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fixed
open DoubleRelay.Bobbin
open Watch.Four.Rail.Fifo.Compact
set_option maxHeartbeats 1300000
set_option maxRecDepth 6300
set_option Elab.async false

def board (x : Nat) (s : ListOf) :=
  build Track.Fixed.P (Forecast.word x) Tap.Fixed.mask Tap.Fixed.pin s

theorem start (x : Nat) (s : ListOf) :
    Full Track.Fixed.P (Forecast.word x) Tap.Fixed.mask Tap.Fixed.pin s ∧
      (Tap.Fixed.stepBit x 0=true ↔
        (Track.step Forecast.control (Forecast.initial x))[0]?=some Forecast.finalLetter) := by
  let v := Track.Fixed.start x
  have l := Weave.Counter.Small.present v
  have g := (Weave.Counter.Small.correct Universal.program v).1 0 l
  have f := Forecast.load Forecast.alphabet Forecast.control l
  have p := Meter.source Forecast.alphabet Forecast.control (Weave.Counter.Small.nonempty _)
    g f Tap.Fixed.mask Forecast.finalLetter s
  dsimp only at p
  rw [show Forecast.address Forecast.alphabet Forecast.finalLetter=Tap.Fixed.pin
    from Forecast.position] at p
  exact p

theorem timing (x : Nat) (s : ListOf) :
    ∃T,Execute (board x s) T s (Tap.Fixed.stepBit x 0) :=
  ⟨_,(start x s).1.2.2.2.2⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fixed
