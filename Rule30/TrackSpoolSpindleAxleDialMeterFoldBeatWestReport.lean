import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestBranch

/-!
One branch instruction. A nontrivial signed test writes
the negated high-phase letter. A physical NOT restores its polarity
and the following exit chooses one or two persistent copies.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
open Carrier (ray)
open HiddenTile.Ivy.Fifo (Word)
open Watch.Four.Rail.Fifo.Compact
open DoubleRelay.Bobbin
open Rule30.Transit.West
set_option maxHeartbeats 2900000
set_option maxRecDepth 5200
set_option Elab.async false

def invert : Script := [(false,3)]

theorem restore (b : Bool) : Gates.result invert (Guard.test Guard.sense b)=b := by
  rw [Guard.logic.2]
  cases b <;> decide +kernel

variable {x : Row} {m n r : Nat} {a b : Bool} {p : Int}

structure Reports (x : Row) (n : Nat) (a b : Bool) : Prop where
  delivered : ray x n 15=(!b)
  restored : ray x (n+16) 15=b
  output : Fan x (n+31) a b

theorem Passage.reports (h : Passage x Guard.sense invert a b n r p) : Reports x n a b := by
  have i := h.gate.data.value
  rw [Guard.logic.2] at i
  have d := h.gate
  rw [Piped,program] at d
  have q := d.run
  rw [Gates.compute,Gates.length,restore,←Carrier.add] at q
  have u := h.branch
  rw [restore,show endAt n invert=n+31 by unfold endAt; simp [invert]] at u
  exact ⟨i,q.data.value,u⟩

theorem Reports.cells (h : Reports x n a b) (k : Nat) :
    let t := n+43+4*k
    Rule30.run x t (15-↑t)=b ∧ Rule30.run x t (22-↑t)=(b && a) := by
  have z := h.output.both k
  rw [show n+31+(12+4*k)=n+43+4*k by omega] at z
  exact z

namespace Fixed

theorem transfer (x k : Nat) (l : 0<m) (a : Bool) :
    Reports (fork x k Guard.sense m invert a) (contact x k Guard.sense m)
      a (Tap.Fixed.stepBit x k) :=
  (branch x k Guard.logic.1 l invert a).reports

theorem head (x : Nat) (l : 0<m) (a : Bool) :
    Reports (fork x 0 Guard.sense m invert a) (contact x 0 Guard.sense m)
      a (Tap.Fixed.stepBit x 0) ∧
      (Tap.Fixed.stepBit x 0=true ↔
        (Track.step Forecast.control (Forecast.initial x))[0]?=some Forecast.finalLetter) :=
  ⟨transfer x 0 l a,(first x Guard.logic.1 l invert).2⟩

end Fixed
end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
