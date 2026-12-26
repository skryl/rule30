import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerProgram
import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerAlign

/-! A fully internal stationary conditional alarm on the
last accumulated count. Each test samples a real counter and its
result is a marker consumed by further physical instructions.
All dates used to prepare the dock depend only on the dimensions. -/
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
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Feedback
open Grid.Revisit.PhaseCounter
open Borrow
open HiddenTile.Register (detector)

def count (w : List Bool) (p : Program) := result p (w.count true)
def pads (w : List Bool) (p : Program) :=
  align (index w (script p)) (Sensor.dateAt w (script p) true 0)
def slots (w : List Bool) (p : Program) := w ++ List.replicate (pads w p) false
def cut (w : List Bool) (p : Program) := index (slots w p) (script p)
def contact (w : List Bool) (p : Program) :=
  Sensor.dateAt (slots w p) (script p) true 0
def shift (w : List Bool) (p : Program) := Sensor.position (cut w p) (contact w p)
def board (w : List Bool) (p : Program) :=
  Sensor.placed (slots w p) (script p) false true 0
def raw (w : List Bool) (p : Program) :=
  Sensor.native (slots w p) (script p) false true 0
def endTape (w : List Bool) (p : Program) :=
  mount true (Sensor.install false true 0 (Sensor.endTape (contact w p)))

theorem weight (w : List Bool) (p : Program) :
    (slots w p).count true=w.count true := by
  simp [slots,List.count_append,List.count_replicate]

theorem phase (w : List Bool) (p : Program) :
    pads w p≤34 ∧ shift w p%35=0 := by
  have u := alignment (index w (script p)) (Sensor.dateAt w (script p) true 0)
  have h : cut w p=index w (script p)+715*pads w p := by
    simp only [cut,index,Register.Echo.port,Output.cut,Carrier29.port,slots,
      List.length_append,List.length_replicate]
    omega
  have t : contact w p=Sensor.dateAt w (script p) true 0+488*pads w p := by
    simp only [contact,Sensor.dateAt,Output.time,Fan.base,slots,
      List.length_append,List.length_replicate]
    omega
  rw [shift,h,t]
  exact u

theorem left (w : List Bool) (p : Program) :
    HiddenTile.Restart.Past (board w p) (Landing.limit (contact w p) (contact w p)) :=
  (Sensor.landing (slots w p) (script p) false true 0
    (by omega) (by intro h;contradiction)).past

theorem right (w : List Bool) (p : Program) (i : Int) (e : 19≤i+shift w p) :
    board w p i=Wall.eastern 0 i := by
  have f : board w p i=Carrier29.east 0 (i+shift w p+1).toNat :=
    Sensor.beyond _ _ _ _ _ i e
  have h := (phase w p).2
  rw [f,Wall.eastern,Carrier29.east,Carrier29.east]
  rw [show (i+shift w p+1).toNat%35=((i-↑(715*0:Nat)+1)%35).toNat%35 by omega]

theorem alarm (w : List Bool) (p : Program) (t : Nat) :
    detector.fires (run (board w p) t) ↔ t=Dock.date (contact w p) ∧ count w p=0 := by
  have u : Output.value (slots w p) (script p)=count w p := by
    rw [Output.value,weight];rfl
  rw [board,Sensor.alarm _ _ _ _ _ (by omega) (by intro h;contradiction),
    u,Sensor.active,anyTest]
  simp [Sensor.answer,contact]

theorem armed (w : List Bool) (p : Program) :
    Rearm.Machine (frame (raw w p) (Fan.base (slots w p)))
      (Carrier29.port (slots w p)) (w.count true)
      (install p (endTape w p)) := by
  have g := Rearm.arm_read (slots w p) (install p (endTape w p))
  rw [weight] at g
  exact g

theorem transported (w : List Bool) (p : Program) (t : Nat) (i : Int) :
    run (board w p) t (i+↑t-shift w p)=frame (raw w p) t i :=
  Sensor.same _ _ _ _ _ _ _

theorem high (w : List Bool) (p q : Program) (d : Test) (u : List Op) :
    let all := p++⟨d,u⟩::q
    let t := Fan.base (slots w all)+(duration p+(Rearm.ticks d.lead+moment d.mode 0))
    let n := Carrier29.port (slots w all)+size p+Rearm.span d.lead+9727
    run (board w all) t (-↑n+↑t-shift w all)=d.take (count w p) := by
  dsimp only
  rw [transported,Ruler.add]
  exact test d u (armed _ _)

theorem live (w : List Bool) (p q : Program) (d : Test) (u v : List Op) :
    let all := p++⟨d,u++v⟩::q
    let a := d.take (count w p)
    let t := Fan.base (slots w all)+(duration p+(d.duration+ticks u+29*cost u a))
    let n := Carrier29.port (slots w all)+size p+d.width+rays u
    run (board w all) t (1-↑n+↑t-shift w all)=(!eval u a) := by
  dsimp only
  rw [transported,Ruler.add]
  exact charged d u v (armed _ _)

end Feedback

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
