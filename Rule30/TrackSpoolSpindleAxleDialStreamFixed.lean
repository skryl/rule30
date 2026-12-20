import Rule30.TrackSpoolSpindleAxleDialStreamProgram

/-!
The fixed eight-rule source feeds the initial selector. A uniform
period-2644 western tape then writes an infinite stream of alternating
bits. The clock moves, and does not detect cyclic tag termination.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Stream.Fixed
open DoubleRelay.Bobbin
open Watch.Four.Rail.Fifo.Compact
set_option maxHeartbeats 1300000
set_option maxRecDepth 6300
set_option Elab.async false

def board (x : Nat) (s : Schedule) :=
  seed Track.Fixed.P (Forecast.word x) Tap.Fixed.mask Tap.Fixed.pin s

theorem start (x : Nat) (s : Schedule) :
    Full Track.Fixed.P (Forecast.word x) Tap.Fixed.mask Tap.Fixed.pin s ∧
      (Tap.Fixed.stepBit x 0=true ↔
        (Track.step Forecast.control (Forecast.initial x))[0]?=some Forecast.finalLetter) := by
  let v := Track.Fixed.start x
  have l := Weave.Counter.Small.present v
  have g := (Weave.Counter.Small.correct Universal.program v).1 0 l
  have f := Forecast.load Forecast.alphabet Forecast.control l
  have p := Stream.source Forecast.alphabet Forecast.control (Weave.Counter.Small.nonempty _)
    g f Tap.Fixed.mask Forecast.finalLetter s
  dsimp only at p
  rw [show Forecast.address Forecast.alphabet Forecast.finalLetter=Tap.Fixed.pin
    from Forecast.position] at p
  exact p

theorem clock (x : Nat) :
    ∃T L : Nat,Pulse.Blank (board x rotor) L ∧
      Forever (board x rotor) T L (Tap.Fixed.stepBit x 0) := by
  have z := (start x rotor).1.2
  exact ⟨_,_,z.1,z.2.2.2 rfl⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Stream.Fixed
