import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatGuardProgram

/-!
The fixed source can start any stationary controller from the zero
test of a signed tape. Each externally indexed snapshot has its own
initial row. The first row also carries the full proved projection.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Fixed
open DoubleRelay.Bobbin
open Parity.Borrow (close)
open Watch.Four.Rail.Fifo.Compact
open LampStop.Borrow.Toggle
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500
set_option Elab.async false

def board (x k : Nat) (u : ListOf) (m : Nat) (y : Row) :=
  build Track.Fixed.P (Tap.Fixed.word x k) Tap.Fixed.mask Tap.Fixed.pin u m y
def contact (x k : Nat) (u : ListOf) (m : Nat) :=
  date (epoch (startTime Track.Fixed.P (Tap.Fixed.word x k)) m u.length)

variable {u : ListOf} {m : Nat}

theorem first (x : Nat) (s : safe u) (l : 0<m) (y : Row) :
    Full Track.Fixed.P (Forecast.word x) Tap.Fixed.mask Tap.Fixed.pin u m y ∧
      (Tap.Fixed.stepBit x 0=true ↔
        (Track.step Forecast.control (Forecast.initial x))[0]?=some Forecast.finalLetter) := by
  let v := Track.Fixed.start x
  have a := Weave.Counter.Small.present v
  have g := (Weave.Counter.Small.correct Universal.program v).1 0 a
  have f := Forecast.load Forecast.alphabet Forecast.control a
  have z := Guard.source Forecast.alphabet Forecast.control (Weave.Counter.Small.nonempty _)
    g f Tap.Fixed.mask Forecast.finalLetter s l y
  dsimp only at z
  rw [show Forecast.address Forecast.alphabet Forecast.finalLetter=Tap.Fixed.pin
    from Forecast.position] at z
  exact z

theorem prepare {P : HiddenTile.Ivy.Fifo.Word} (w : HiddenTile.Ivy.Fifo.Word)
    (f : Reel.Mask) (j : Nat) (g : P[0]?=some true) (s : safe u) (l : 0<m) (y : Row) :
    Contact.Landed (build P w f j u m y) y (test u (Tap.signal w j))
      (date (epoch (startTime P w) m u.length)) := by
  let r := Pass.depth w
  let D := Reel.echo P r f
  obtain ⟨a,b⟩ := Tap.accepted w j
  have q := Bank.selected (D:=D) (w:=w) a b g
  exact reached q.boot (s _) y l

theorem snapshot (x k : Nat) (s : safe u) (l : 0<m) (y : Row) :
    Contact.Landed (board x k u m y) y (test u (Tap.Fixed.stepBit x k)) (contact x k u m) :=
  prepare (Tap.Fixed.word x k) Tap.Fixed.mask Tap.Fixed.pin
    (Herald.starts Forecast.alphabet Forecast.control) s l y

theorem zero (x k : Nat) (s : safe u) (l : 0<m) (y : Row) :
    Contact.Landed (board x k (close u) m y) y (decide (count u (Tap.Fixed.stepBit x k)=0))
      (contact x k (close u) m) := by
  have a : safe (close u) := fun b=>by rw [(Parity.Borrow.closed u b).1];exact s b
  have z := snapshot x k a l y
  rw [testClose] at z
  exact z

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Guard.Fixed
