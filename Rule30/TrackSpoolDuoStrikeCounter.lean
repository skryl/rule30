import Rule30.TrackSpoolDuoStrikePin
import Rule30.TrackSpoolDuoJointCounter

/-! A surviving one-hot site of the generated tape has a direct
causal path to the two-counter zero-test input. This diagnostic
also works beside the independently driven western detector. -/
namespace Rule30.TrackSpool.Duo.Machine
open DoubleRelay.Bobbin Weave Counter
open HiddenTile.Register (detector)
set_option Elab.async false
set_option maxHeartbeats 300000

variable {n : Nat} (p : Program (Fin n)) (s : Two.Config (Fin n))
  (live : ¬Two.stopped p s)
include live

theorem causal {x : Row} {z : Int}
    (d : Installed (Small.symbols n) (Small.machine p) x z (startFrame s)) :
    Strike.Responds (Small.symbols n) (Small.machine p) (Small.input s) x z
      (decide (chosen (order p s.pc) s=0)) := by
  have safe := (Small.correct p s).1
  have e : Track.Ready (Small.machine p) (Small.input s) := safe 0 (Small.present s)
  have g := Track.initial (Small.present s)
  have l := first p s live
  have e' := Duo.readyNext (Small.symbols n) _ (Small.nonempty p) g e
    (by rw [l];decide) safe
  have h : pin p s=(Track.step (Small.machine p) (Small.input s)).any (Small.machine p).flag :=
    Duo.fixedSignal _ _ (Small.nonempty _) _ g e e' l (second p s live)
  rw [←zero p s live,h]
  exact Strike.witness (Small.nonempty p) d safe (by rw [l];decide) (second p s live)

theorem joint : Strike.Responds (Small.symbols n) (Small.machine p) (Small.input s)
    (Joint.counter p s) (Joint.anchor (Small.symbols n) (Small.machine p) (Small.input s).length)
    (decide (chosen (order p s.pc) s=0)) :=
  causal p s live (Joint.east _ _ _)

end Rule30.TrackSpool.Duo.Machine
