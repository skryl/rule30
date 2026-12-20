import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnPulseProgram

/-!
One actual fixed eight-phase snapshot. After the setup visits the
next-letter bit selects a signed counter update or a hold. That
input is generated within the evolution, not supplied as data.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Pulse.Fixed
open DoubleRelay.Bobbin
open Watch.Four.Rail.Fifo.Compact
open Guard (sense)
set_option maxHeartbeats 1500000
set_option maxRecDepth 5900
set_option Elab.async false

def board (i k : Nat) (w : Row) (x y : Bool) :=
  build Track.Fixed.P (Tap.Fixed.word i k) Tap.Fixed.mask Tap.Fixed.pin sense w true x y

theorem first (i : Nat) (w : Row) (x y : Bool) :
    Full Track.Fixed.P (Forecast.word i) Tap.Fixed.mask Tap.Fixed.pin sense w true x y ∧
      (Tap.Fixed.stepBit i 0=true ↔
        (Track.step Forecast.control (Forecast.initial i))[0]?=some Forecast.finalLetter) := by
  let v := Track.Fixed.start i
  have a := Weave.Counter.Small.present v
  have g := (Weave.Counter.Small.correct Universal.program v).1 0 a
  have f := Forecast.load Forecast.alphabet Forecast.control a
  have t := (Forecast.projection Forecast.alphabet Forecast.control
    (Weave.Counter.Small.nonempty _) g f).1
  have q := (Stock.Fixed.first i Guard.logic.1 w x y).2
  exact ⟨complete (Herald.starts Forecast.alphabet Forecast.control)
    t Tap.Fixed.mask Tap.Fixed.pin Guard.logic.1 w true x y,q⟩

theorem update (i k : Nat) (w : Row) (x y : Bool) :
    Update (board i k w x y) (Stock.Fixed.visit i k sense) (Tap.Fixed.stepBit i k) x y :=
  Link.update (prepare (Herald.starts Forecast.alphabet Forecast.control) (Tap.Fixed.word i k)
    Tap.Fixed.mask Tap.Fixed.pin Guard.logic.1 w true x y)

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Pulse.Fixed
