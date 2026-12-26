import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerQuadChoice

/-! Each delayed receiver launches the next actual
charge. Changing its rightmost bit in a separate causal diagnostic
changes all subsequent lag measurements when the third pin is enabled,
including on the positive input branch. -/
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
set_option maxRecDepth 3000
set_option maxHeartbeats 2600000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Balance.Quad
open Rearm (Machine West)
variable {v : Plan} {t j : Nat} {w : List Bool} {b : Bool}

def moment (v : Plan) (w : List Bool) (t j : Nat) := t+21618*j+9761+delay v (count w+j)
def triggerRay (t j : Nat) := t-1023+29332*j+14666

theorem live (h : Tile.first (row v w b) t) (j : Nat) :
    Machine (frame (row v w b) (moment v w t j)) (triggerRay t j) 0 (third v (count w+j)) := by
  have l : 1025≤t := by
    rw [((exactly _ _ _ _).mp h).2]
    unfold whenZero
    omega
  have y := (added (active h j)).2.2.2
  have f := cellFixed (cellFixed (fixed v (count w+j+1)) (!(v (count w+j)).2))
    (!(v (count w+j)).1)
  have a := y.live
  change Arrival _ _ _ (delay v (count w+j)) at a
  rw [show delay v (count w+j)=delay v (count w+j)+29*0 by omega] at a
  have m := Rearm.common (s:=third v (count w+j)) y.space a (by
    unfold third delay
    rw [fixedPeriods f]
    exact y.west)
  rw [←Ruler.add,←Ruler.add,show t-1019+21618*j+(10780+delay v (count w+j))=
    moment v w t j by unfold moment;omega] at m
  exact m

def sampleAt (v : Plan) (w : List Bool) (b : Bool) (t j : Nat) (e : Bool) :=
  Tile.tap (frame (row v w b) (moment v w t j)) (triggerRay t j) 0 e

theorem drive (h : Tile.first (row v w b) t) (j r : Nat) (e : Bool) :
    let i := count w+j
    let c := (!e && !(v i).1).toNat+(!(v i).2).toNat
    Machine (frame (sampleAt v w b t j e) (9761+21560*r)) (triggerRay t j+14666+29332*r)
      (c+2*r) (feed v (i+1+r)) := by
  have a := tapped (p:=!(v (count w+j)).1) (q:=true)
    (s:=fourth v (count w+j)) (live h j) e
  have z := forward (cellStep a) r
  rw [←Ruler.add,←Ruler.add,←Nat.add_assoc 4371,Nat.add_assoc (triggerRay t j),Bool.and_true] at z
  exact z

theorem unedited (v : Plan) (w : List Bool) (b : Bool) (t j : Nat) :
    sampleAt v w b t j false=frame (row v w b) (t+21618*j+10780+delay v (count w+j)) := by
  rw [sampleAt,Tile.tap,Pilot.flip,if_neg (by decide),←Ruler.add,
    show moment v w t j+(1019+29*0)=t+21618*j+10780+delay v (count w+j) by
      unfold moment;omega]

theorem intervention (h : Tile.first (row v w b) t) (j : Nat) (i : Int) :
    let z := sampleAt v w b t j false
    let u := delay v (count w+j)
    sampleAt v w b t j true i=
      (if i+↑(t+21618*j+10780+u:Nat)= -4355-7714*↑j+↑u then !(z i) else z i) := by
  have l : 1025≤t := by
    rw [((exactly _ _ _ _).mp h).2]
    unfold whenZero
    omega
  dsimp only [sampleAt,Tile.tap,Pilot.flip]
  have e : i= -↑(triggerRay t j+1430+62:Nat) ↔
      i+↑(t+21618*j+10780+delay v (count w+j):Nat)=
        -4355-7714*↑j+↑(delay v (count w+j)) := by unfold triggerRay;omega
  simp only [e,if_true,Bool.false_eq_true,if_false]

end Product.Balance.Quad

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
