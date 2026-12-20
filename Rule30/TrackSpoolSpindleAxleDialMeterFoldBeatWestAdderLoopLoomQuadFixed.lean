import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomQuadSource

/-!
The projected next letter starts an indefinitely repeating arithmetic block.
Taking a different k below supplies another initial row. No assertion
about detecting all later halts on a single row is made here.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad

open DoubleRelay.Bobbin
open Watch.Four.Rail.Fifo.Compact
set_option maxRecDepth 6100
set_option maxHeartbeats 2100000
set_option Elab.async false

variable {w : Source} {m : Nat}

theorem fromController {α : Type} (a : Track.Alphabet α) (c : Track.Controller α)
    (ne : ∀x b,c.kind x≠.halt → c.output b x≠[]) {z : List α}
    (g : Track.Ready c z) (h : Forecast.Front a c z w)
    (f : Reel.Mask) (x : α) (l : 0<m) (data : Load) :
    let P := a.program c
    let j := Forecast.address a x
    Projection P w f j m data ∧
    (Tap.signal w j=true ↔ (Track.step c z)[0]?=some x) ∧
    Live (machine P w f j m data) (issue (Guard.startTime P w) m)
      (Guard.age w) (point P w m) (Tap.signal w j) data := by
  have t := (Forecast.projection a c ne g h).1
  exact ⟨projection t _ _ _ _ _, (Tap.on _ _).trans (Forecast.nextLetter a c ne g h x),
    live _ _ _ (Herald.starts a c) l data⟩

namespace Fixed

def board (x k m : Nat) (data : Load) :=
  machine Track.Fixed.P (Tap.Fixed.word x k) Tap.Fixed.mask Tap.Fixed.pin m data
def date (x k m : Nat) :=
  issue (Guard.startTime Track.Fixed.P (Tap.Fixed.word x k)) m
def mark (x k m : Nat) :=
  point Track.Fixed.P (Tap.Fixed.word x k) m

theorem connected (x k : Nat) (l : 0<m) (data : Load) :
    Live (board x k m data) (date x k m) (Guard.age (Tap.Fixed.word x k))
      (mark x k m) (Tap.Fixed.stepBit x k) data :=
  live (Tap.Fixed.word x k) Tap.Fixed.mask Tap.Fixed.pin
    (Herald.starts Forecast.alphabet Forecast.control) l data

theorem first (x : Nat) (l : 0<m) (data : Load) :
    Projection Track.Fixed.P (Forecast.word x) Tap.Fixed.mask Tap.Fixed.pin m data ∧
    (Tap.Fixed.stepBit x 0=true ↔
      (Track.step Forecast.control (Forecast.initial x))[0]?=some Forecast.finalLetter) ∧
    Live (board x 0 m data) (date x 0 m) (Guard.age (Forecast.word x))
      (mark x 0 m) (Tap.Fixed.stepBit x 0) data := by
  let z := Track.Fixed.start x
  have a := Weave.Counter.Small.present z
  have g := (Weave.Counter.Small.correct Universal.program z).1 0 a
  have f := Forecast.load Forecast.alphabet Forecast.control a
  have t := fromController Forecast.alphabet Forecast.control (Weave.Counter.Small.nonempty _)
    g f Tap.Fixed.mask Forecast.finalLetter l data
  dsimp only at t
  rw [show Forecast.address Forecast.alphabet Forecast.finalLetter=Tap.Fixed.pin from Forecast.position] at t
  exact t

end Fixed
end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
