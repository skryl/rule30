import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnTempoProgram

/-!
One fixed eight-phase snapshot with an alternating receiver.
The initial snapshot additionally instantiates the front theorem.
The index k chooses a snapshot at preparation. This theorem does
not feed a later snapshot back into the same execution.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo.Fixed
open DoubleRelay.Bobbin
open Watch.Four.Rail.Fifo.Compact
open Guard (sense)
set_option maxHeartbeats 1400000
set_option maxRecDepth 5700
set_option Elab.async false

def board (i k : Nat) (x y a : Bool) :=
  build Track.Fixed.P (Tap.Fixed.word i k) Tap.Fixed.mask Tap.Fixed.pin x y a

theorem first (i : Nat) (x y a : Bool) :
    Full Track.Fixed.P (Forecast.word i) Tap.Fixed.mask Tap.Fixed.pin x y a ∧
      (Tap.Fixed.stepBit i 0=true ↔
        (Track.step Forecast.control (Forecast.initial i))[0]?=some Forecast.finalLetter) := by
  let v := Track.Fixed.start i
  have r := Weave.Counter.Small.present v
  have g := (Weave.Counter.Small.correct Universal.program v).1 0 r
  have f := Forecast.load Forecast.alphabet Forecast.control r
  have z := source Forecast.alphabet Forecast.control (Weave.Counter.Small.nonempty _)
    g f Tap.Fixed.mask Forecast.finalLetter x y a
  dsimp only at z
  rw [show Forecast.address Forecast.alphabet Forecast.finalLetter=Tap.Fixed.pin
    from Forecast.position] at z
  exact z

theorem ready (i k : Nat) (x y a : Bool) :
    Ready Track.Fixed.P (Tap.Fixed.word i k) Tap.Fixed.mask Tap.Fixed.pin x y a :=
  prepare (Herald.starts Forecast.alphabet Forecast.control) (Tap.Fixed.word i k)
    Tap.Fixed.mask Tap.Fixed.pin x y a

theorem cause (i k : Nat) (x y a : Bool) :
    let m := Tap.Fixed.word i k
    let r := Stock.Fixed.visit i k sense
    Impact (board i k x y a) r (Guard.age m)
      (spot Track.Fixed.P m) (choose r x y a) (Tap.Fixed.stepBit i k) :=
  (ready i k x y a).2

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo.Fixed
