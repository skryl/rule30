import Rule30.TrackSpoolSpindleAxleDialMeterCycleProgram

/-!
The concrete fixed eight-rule program. The chosen next-letter bit
travels into every Boolean/signed controller and the last countdown.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Cycle.Fixed
open DoubleRelay.Bobbin
open Watch.Four.Rail.Fifo.Compact
open Zero (Script)
set_option maxHeartbeats 1400000
set_option maxRecDepth 6400
set_option Elab.async false

def board (x : Nat) (s : Script) (u : ListOf) (e : Bool) (p : Pair) :=
  build Track.Fixed.P (Forecast.word x) Tap.Fixed.mask Tap.Fixed.pin s u e p

variable {s : Script} {u : ListOf}

theorem first (x : Nat) (z : Safe s u) (e : Bool) (p : Pair) :
    Full Track.Fixed.P (Forecast.word x) Tap.Fixed.mask Tap.Fixed.pin s u e p ∧
      (Tap.Fixed.stepBit x 0=true ↔
        (Track.step Forecast.control (Forecast.initial x))[0]?=some Forecast.finalLetter) := by
  let v := Track.Fixed.start x
  have l := Weave.Counter.Small.present v
  have g := (Weave.Counter.Small.correct Universal.program v).1 0 l
  have f := Forecast.load Forecast.alphabet Forecast.control l
  have a := Cycle.source Forecast.alphabet Forecast.control (Weave.Counter.Small.nonempty _)
    g f Tap.Fixed.mask Forecast.finalLetter z e p
  dsimp only at a
  rw [show Forecast.address Forecast.alphabet Forecast.finalLetter=Tap.Fixed.pin
    from Forecast.position] at a
  exact a

theorem active (x : Nat) (z : Safe s u) (e : Bool) (p : Pair) :
    ∃T,Live (board x s u e p) T (Tap.Fixed.stepBit x 0) s u e p :=
  ⟨_,(first x z e p).1.2.2.2.2⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Cycle.Fixed
