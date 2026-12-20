import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnProgram
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardSignal

/-!
An arbitrary indexed snapshot drives the live polling gate. A
particular signed tape makes the first data-dependent release pin
the XOR of the literal x and the generated next-letter bit. The
stationary controller still reports the initial NOR, separately.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Stock.Fixed
open DoubleRelay.Bobbin
open Watch.Four.Rail.Fifo.Compact
open Guard (startTime sense)
set_option maxHeartbeats 1450000
set_option maxRecDepth 6400
set_option Elab.async false

def board (i k : Nat) (u : ListOf) (w : Row) (x y : Bool) :=
  build Track.Fixed.P (Tap.Fixed.word i k) Tap.Fixed.mask Tap.Fixed.pin u w x y
def visit (i k : Nat) (u : ListOf) :=
  polls (startTime Track.Fixed.P (Tap.Fixed.word i k)) u.length

variable {u : ListOf}

theorem first (i : Nat) (s : safe u) (w : Row) (x y : Bool) :
    Full Track.Fixed.P (Forecast.word i) Tap.Fixed.mask Tap.Fixed.pin u w x y ∧
      (Tap.Fixed.stepBit i 0=true ↔
        (Track.step Forecast.control (Forecast.initial i))[0]?=some Forecast.finalLetter) := by
  let v := Track.Fixed.start i
  have a := Weave.Counter.Small.present v
  have g := (Weave.Counter.Small.correct Universal.program v).1 0 a
  have f := Forecast.load Forecast.alphabet Forecast.control a
  have z := Stock.source Forecast.alphabet Forecast.control (Weave.Counter.Small.nonempty _)
    g f Tap.Fixed.mask Forecast.finalLetter s w x y
  dsimp only at z
  rw [show Forecast.address Forecast.alphabet Forecast.finalLetter=Tap.Fixed.pin
    from Forecast.position] at z
  exact z

theorem snapshot (i k : Nat) (s : safe u) (w : Row) (x y : Bool) :
    Running Track.Fixed.P (Tap.Fixed.word i k) Tap.Fixed.mask Tap.Fixed.pin u w x y :=
  prepare (Herald.starts Forecast.alphabet Forecast.control)
    (Tap.Fixed.word i k) Tap.Fixed.mask Tap.Fixed.pin s w x y

theorem logic (i k : Nat) (w : Row) (x y : Bool) :
    readPin (board i k sense w x y) (visit i k sense) = (x ^^ Tap.Fixed.stepBit i k) := by
  have g := Link.pin (snapshot i k Guard.logic.1 w x y)
  have rhs (b : Bool) :
      ((!x) ^^ (decide (count sense b=0) && !Meter.value sense b))=(x ^^ b) := by
    change ((!x) ^^ Guard.test sense b)=(x ^^ b)
    rw [Guard.logic.2]
    cases x <;> cases b <;> rfl
  rw [rhs] at g
  exact g

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Stock.Fixed
