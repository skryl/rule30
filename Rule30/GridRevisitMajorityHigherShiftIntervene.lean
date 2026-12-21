import Rule30.GridRevisitMajorityHigherShiftDock

namespace Rule30.Grid.Revisit.Majority.Higher.Shift.Receiver
open RingScan (Tape)
open Rule30.Selector.Weighted (total)
open Grid.Revisit.PhaseCounter hiding value read
open LampStop.Borrow
open LampStop.Borrow.Script (Job code ticks value)
open HiddenTile.Register (detector)
open Lever.Sweep.Patch (Break read)
open HiddenTile.Relay (put)
set_option Elab.async false
set_option maxHeartbeats 1000000

variable (w : List Nat) (r : Nat) (v : List Job) (a : Tape)

theorem intervene {t : Nat} (l : 0<t) (e : t≤r) (c : Bool) (s : Nat) :
    let x := run (board w r v a) (beginAt w t)
    let p := site w r v+1-↑t+1
    x p=phase (input w a) t ∧
    (detector.fires (run (put x p c) s) ↔
      s+beginAt w t=date w r v ∧ value (phase c (r-t)) v=true) := by
  dsimp only
  have h := (issued w r v a).intervene l e c
  dsimp only at h
  rw [beginAt,run_add]
  refine ⟨h.1,?_⟩
  have q := h.2.reached (position w r v)
  let y := put (run (start w r v a) (1+t)) (site w r v+1-↑t+1) c
  have z : Landing.Boundary y (deadline w r v) (r-t+(ticks v+1)) (value (phase c (r-t)) v) := by
    refine ⟨fun i g => ?_,?_⟩
    · rw [run_add];exact q.west i g
    rw [run_add];exact q.control
  exact z.detect (k:=beginAt w t) (by unfold deadline beginAt;omega) s

end Rule30.Grid.Revisit.Majority.Higher.Shift.Receiver
