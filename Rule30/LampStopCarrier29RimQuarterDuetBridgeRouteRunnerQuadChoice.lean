import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerQuadArrival

/-! At the scheduled offsets for all smaller sums
even the raw gate stays low, and the first event at the actual sum
selects a local word. The count is obtained from two physical charges. -/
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
set_option maxRecDepth 2700
set_option maxHeartbeats 2200000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Balance.Quad
open Rearm (Machine West)
variable {v : Plan} {t j r : Nat} {w : List Bool} {b : Bool}

theorem probe (h : Tile.first (row v w b) t) (j r : Nat) (l : 29*r≤delay v (count w+j)) :
    run (row v w b) (t+21618*j+10780+29*r) (-4355-7714*↑j+29*↑r)=
      decide (29*r=delay v (count w+j)) := by
  have m := (added (active h j)).2.2.2
  unfold delay at l ⊢
  have f := (wires (p:=!(v (count w+j)).1) (q:=true) m (i:=r) (by omega)).1
  have u : 1025≤t := by
    rw [((exactly v w b t).mp h).2]
    unfold whenZero
    omega
  unfold flag at f
  simp only [←Ruler.add] at f
  rw [Ruler.frame,show t-1019+21618*j+10780+(1019+29*r)=t+21618*j+10780+29*r by omega,
    show (-↑(t-1023+29332*j+14666+1492:Nat):Int)+↑(t+21618*j+10780+29*r:Nat)=
        -4355-7714*↑j+29*↑r by omega] at f
  rw [f,decide_eq_decide]
  omega

theorem choose (h : Tile.first (row v w b) t) (j r : Nat) (l : 29*r≤delay v (count w+j)) :
    arrives (row v w b) j (29*r) (t+21618*j+10780+29*r) ↔
      29*r=delay v (count w+j) := by
  constructor
  · intro a
    have f := a.1 0 (by decide)
    rw [Int.natCast_zero,Int.sub_zero,show (↑(29*r:Nat):Int)=29*↑r by omega,probe h j r l] at f
    exact of_decide_eq_true f
  intro e
  rw [e]
  exact delayed h j

end Product.Balance.Quad

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
