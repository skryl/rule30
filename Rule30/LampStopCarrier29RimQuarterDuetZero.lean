import Rule30.LampStopCarrier29RimCode
import Rule30.LampStopCarrier29RimQuarterDuetDock

/-! An exact zero detector operating before the full count is consumed. With count 16j the same live two-bit word and its flag then perform j rounds and all seven terminal operations. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet

namespace Sensor
open Output (Script)
open Grid.Revisit.PhaseCounter
open Borrow
open HiddenTile.Register (detector)

theorem exactZero (v : List Bool) (u : Script) (t : Nat) :
    detector.fires (run (placed v u false true 0) t) ↔
      t=Dock.date (dateAt v u true 0) ∧ Output.value v u=0 := by
  rw [alarm v u false true 0 (by omega) (by intro h;contradiction)]
  simp [active,answer,running,lag,halfUp,odd]
  omega

theorem raw (v : List Bool) (u : Script) (r : Nat)
    (l : Output.value v u=16*r) :
    Cue (frame (native v u false true 0) (age v u true)) (index v u)
      r false true ⟨true,1⟩ := by
  have p : lag true (Output.value v u)=4*r := by
    rw [l]
    simp [lag,halfUp,odd,show (16*r+1)/2=8*r by omega,show 8*r%2=0 by omega]
    omega
  have z := still v u false true 0 r p
  rw [l,show odd (16*r)=false by unfold odd;simp;omega,
    show lowBit true (16*r)=true by unfold lowBit halfUp odd;simp;omega] at z
  exact z

theorem left (v : List Bool) (u : Script) :
    let T := dateAt v u true 0
    HiddenTile.Restart.Past (placed v u false true 0) (Landing.limit T T) :=
  (landing v u false true 0 (by omega) (by intro h;contradiction)).past

theorem repeatValue (w : List Bool) :
    Output.value (copies 16 w) Rearm.Select.empty=16*w.count true := tally 16 w

theorem combined (w : List Bool) :
    let v := copies 16 w
    let u := Rearm.Select.empty
    let t := dateAt v u true 0
    (∀i : Nat,detector.fires (run (placed v u false true 0) i) ↔
      i=Dock.date t ∧ w.count true=0) ∧
    Cue (frame (native v u false true 0) (age v u true)) (index v u)
      (w.count true) false true ⟨true,1⟩ := by
  refine ⟨?_,raw _ _ _ (repeatValue w)⟩
  intro i
  rw [exactZero,repeatValue]
  omega

theorem independent (v w : List Bool) (u : Script) (q d : Bool) (r : Nat)
    (h : v.length=w.length) (i : Int)
    (l : i+position (index v u) (dateAt v u d r)≤ -↑(Carrier29.port v)) :
    placed v u q d r i=placed w u q d r i := by
  have a : index v u=index w u := by unfold index Register.Echo.port Output.cut Carrier29.port;rw [h]
  have b : dateAt v u d r=dateAt w u d r := by unfold dateAt Output.time Fan.base;rw [h]
  have c : Carrier29.port v=Carrier29.port w := by unfold Carrier29.port;rw [h]
  have e : Carrier29.offset v=Carrier29.offset w := by unfold Carrier29.offset;rw [h]
  have t : Fan.base v=Fan.base w := by unfold Fan.base;rw [h]
  unfold placed translate native load Rearm.arm
  rw [if_pos l,a,b,c,e,t,if_pos (by rw [←a,←b,←c];exact l)]

end Sensor

end Adjust.Quarter.Duet
end Rule30.LampStop.Carrier29.Rim
