import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPortDelayed

/-! The common-date command controls two separated physical readouts
of the low digit on the installed board. -/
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
set_option maxRecDepth 7200
set_option maxHeartbeats 1450000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial.FourBit.Port.Offset

attribute [local irreducible] Rule30.run Ruler.frame

theorem stockLater (w : List Bool) (j : Nat) :
    Later (frame (board 1 w j true true) (startAt 1 w j)) (width 1) := by
  let s : RingScan.Tape := fun _ => false
  obtain ⟨e,v⟩ := gated (start 1 w j true true s)
  rw [e,Bool.true_and] at v
  obtain ⟨a,b⟩ := convert v
  have h := waiting a
  rw [←Ruler.add,←Ruler.add,←Ruler.add,←Nat.add_assoc (origin w) (costT 1),
    ←Nat.add_assoc _ _ (date _+4), (encoding _ _ _).2.2] at h
  let t := startAt 1 w j
  let x := board 1 w j true true
  let y := row 1 w j true true s
  have u (r : Nat) (i : Int) (l : -↑(ray 1)≤i) : frame x r i=frame y r i :=
    Ruler.same (fun _ g => if_neg (by omega)) _ _ l
  change Later (frame y t) (width 1) at h
  change Later (frame x t) (width 1)
  constructor
  · intro i l
    rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add,u _ _ (by unfold ray;omega),
      u _ _ (by unfold ray;omega),Ruler.add]
    exact h.1 i l
  intro i l
  rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add,←Ruler.add,u _ _ (by unfold ray;omega),
    u _ _ (by unfold ray;omega),Ruler.add,Ruler.add]
  exact h.2 i l

/-- On the positive control branch, the very same single input cell
determines both the immediate low bit and its occurrence after 632
updates. The separate disabled run changes just that one input. -/
theorem remembered (w : List Bool) (j : Nat) :
    let x := board 1 w j true true
    let y := run x (startAt 1 w j)
    let u := Position 1 w j
    let z := HiddenTile.Relay.put y (u+12) false
    let m := count w j
    y (u+12)=true ∧
    run y 4 (u+10)=low (m+1) ∧ run y 632 (u+638)=low (m+1) ∧
    run z 4 (u+10)=low m ∧ run z 632 (u+638)=low m := by
  let x := board 1 w j true true
  let t := startAt 1 w j
  let y := run x t
  let u := Position 1 w j
  let z := HiddenTile.Relay.put y (u+12) false
  have h := readModify 1 w j true true
  dsimp only at h
  rw [h.1,Bool.true_and] at h
  have a := simultaneous 1 w j true true
  dsimp only at a
  rw [(physical 1 w j true true).1,Bool.true_and] at a
  have d := delayedBit a (stockLater w j)
  have e : Sensor.translate z ↑t=set (frame x t) (width 1) false := by
    funext i
    rw [Sensor.translate,show z=HiddenTile.Relay.put y (u+12) false by rfl,
      HiddenTile.Relay.put,set,HiddenTile.Relay.put,Ruler.frame]
    by_cases g : i= -↑(width 1)
    · rw [if_pos (by unfold t u Position ray;omega),if_pos g]
    rw [if_neg (by unfold t u Position ray;omega),if_neg g]
  rw [←e,Ruler.frame,Sensor.move] at d
  have g : tick 1 w j true=startAt 1 w j+632 := by
    rw [(clock _ _ _ _).2]
    rfl
  have v := h.2.2.2.1
  rw [site,g,run_add] at v
  refine ⟨h.2.1.1,h.2.2.1.1,?_,(rawCommand 1 w j true true false).1,?_⟩
  · change run y 632 (u+638)=_
    rw [show u+638=↑(startAt 1 w j+632:Nat)-↑(ray 1)+6 by unfold u Position;omega]
    exact v
  change run z 632 (u+638)=_
  rw [show u+638= -↑(width 1+6:Nat)+↑(632:Nat)+↑t by unfold u t Position ray;omega]
  exact d

end Dial.FourBit.Port.Offset
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
