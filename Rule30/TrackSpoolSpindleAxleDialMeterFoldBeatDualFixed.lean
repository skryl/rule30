import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatDualProgram

/-!
An arbitrary externally indexed snapshot starts the two physical
receivers on one row. The first such row also carries the full
earlier cyclic-tag projection. No second snapshot is generated here.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Dual.Fixed
open DoubleRelay.Bobbin
open Parity.Borrow (close)
open Watch.Four.Rail.Fifo.Compact
open LampStop.Borrow.Toggle
set_option maxHeartbeats 1400000
set_option maxRecDepth 6500
set_option Elab.async false

open Guard (startTime)

def board (x k : Nat) (u : ListOf) (y : Row) :=
  build Track.Fixed.P (Tap.Fixed.word x k) Tap.Fixed.mask Tap.Fixed.pin u y
def contact (x k : Nat) (u : ListOf) :=
  epoch (startTime Track.Fixed.P (Tap.Fixed.word x k)) 128 u.length

variable {u : ListOf}

theorem first (x : Nat) (s : safe u) (y : Row) :
    Full Track.Fixed.P (Forecast.word x) Tap.Fixed.mask Tap.Fixed.pin u y ∧
      (Tap.Fixed.stepBit x 0=true ↔
        (Track.step Forecast.control (Forecast.initial x))[0]?=some Forecast.finalLetter) := by
  let v := Track.Fixed.start x
  have a := Weave.Counter.Small.present v
  have g := (Weave.Counter.Small.correct Universal.program v).1 0 a
  have f := Forecast.load Forecast.alphabet Forecast.control a
  have z := Dual.source Forecast.alphabet Forecast.control (Weave.Counter.Small.nonempty _)
    g f Tap.Fixed.mask Forecast.finalLetter s y
  dsimp only at z
  rw [show Forecast.address Forecast.alphabet Forecast.finalLetter=Tap.Fixed.pin
    from Forecast.position] at z
  exact z

theorem prepare {P : HiddenTile.Ivy.Fifo.Word} (w : HiddenTile.Ivy.Fifo.Word)
    (f : Reel.Mask) (j : Nat) (g : P[0]?=some true) (s : safe u) (y : Row) :
    Journey (build P w f j u y) y (epoch (startTime P w) 128 u.length)
      (count u (Tap.signal w j)).toNat (Meter.value u (Tap.signal w j)) := by
  let r := Pass.depth w
  let D := Reel.echo P r f
  obtain ⟨a,b⟩ := Tap.accepted w j
  have q := Bank.selected (D:=D) (w:=w) a b g
  exact signed q.boot (s _) y

theorem snapshot (x k : Nat) (s : safe u) (y : Row) :
    Journey (board x k u y) y (contact x k u) (count u (Tap.Fixed.stepBit x k)).toNat
      (Meter.value u (Tap.Fixed.stepBit x k)) :=
  prepare (Tap.Fixed.word x k) Tap.Fixed.mask Tap.Fixed.pin
    (Herald.starts Forecast.alphabet Forecast.control) s y

theorem closed (x k : Nat) (s : safe u) (y : Row) :
    Journey (board x k (close u) y) y (contact x k (close u))
      (count u (Tap.Fixed.stepBit x k)).toNat false := by
  have a : safe (close u) := fun b=>by rw [(Parity.Borrow.closed u b).1];exact s b
  have z := snapshot x k a y
  rw [(Parity.Borrow.closed u _).1,(Parity.Borrow.closed u _).2] at z
  exact z

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Dual.Fixed
