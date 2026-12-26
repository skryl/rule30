import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerReserve

/-! Counter with a stationary clocked zero bit. The same
charged program returns with the residual, until depletion. -/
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
set_option maxRecDepth 2100
set_option maxHeartbeats 1700000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product

def bill (p q : Bool) : List Op :=
  [.write false,.write p,.write true,.write q,.charge,.write false,.write false]
def rate (p q : Bool) := 67-(p&&q).toNat
def rounds (p q : Bool) (m : Nat) := (264+4*(p&&q).toNat)*m
def input (m : Nat) := List.replicate (608*m) true ++ List.replicate (407*m) false
def counter (p q : Bool) (m : Nat) :=
  Wall.startFrom 0 (supply (bill p q) 67) (input m)

theorem budget (p q : Bool) :
    67=cost (bill p q) true+rate p q ∧ time (bill p q)+29*67=width (bill p q) ∧
    width (bill p q)=7333 := by cases p <;> cases q <;> decide

theorem length (m : Nat) : (input m).length=0+203*(5*m) := by
  simp [input];omega

theorem launch (p q : Bool) (m : Nat) :
    Rearm.Machine (frame (counter p q m) 6) 2 (17688*m) (supply (bill p q) 67) := by
  have e := Wall.launchFrom (supply (bill p q) 67) _ (length m)
  rw [show 3416*(5*m)+(input m).count true=17688*m by
    simp [input,List.count_append,List.count_replicate];omega] at e
  exact e

theorem spent (p q : Bool) (m j : Nat) (l : j≤rounds p q m) :
    run (counter p q m) (1025+7333*j) (-469)=decide (j=rounds p q m) := by
  have d : rate p q*j≤17688*m ∧ (rate p q*j=17688*m ↔ j=rounds p q m) := by
    cases p <;> cases q <;> simp [rate,rounds] at l ⊢ <;> omega
  have h := zeroAt _ (budget p q).1 (budget p q).2.1 (launch p q m) j d.1
  have g : frame (counter p q m) 6=Sensor.translate (run (counter p q m) 6) 6 := rfl
  rw [(budget p q).2.2,g,Sensor.move,←run_add,
    show 6+(7333*j+1019)=1025+7333*j by omega,
    show decide (rate p q*j=17688*m)=decide (j=rounds p q m) by
      rw [decide_eq_decide];exact d.2] at h
  exact h

theorem backgrounds (p q : Bool) :
    ∃l : Int,∃r : Nat,0<r ∧ ∀m,
      (∀i≤l,counter p q m i=counter p q 1 i ∧ counter p q m (i-r)=counter p q m i) ∧
      ∀i : Int,19+↑(715*(input m).length:Nat)≤i → counter p q m i=Wall.eastern 0 i := by
  have c (m : Nat) (i : Int) (l : i≤ -2) : counter p q m i=counter p q 1 i := by
    rw [counter,counter,Wall.startFrom,Wall.startFrom,if_pos l,if_pos l]
  obtain ⟨b,r,h,_,e⟩ := periodic (budget p q).2.1 (launch p q 1) (by omega)
  refine ⟨-↑(2+width (bill p q):Nat)-↑b,r,h,fun m => ⟨?_,Wall.rightFrom _ _ (length m)⟩⟩
  intro i y
  exact ⟨c m i (by omega),(c m (i-r) (by omega)).trans ((e i y).trans (c m i (by omega)).symm)⟩

end Product

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
