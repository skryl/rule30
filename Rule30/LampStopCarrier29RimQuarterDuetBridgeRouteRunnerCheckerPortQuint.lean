import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPortBoard
import Rule30.LampStopMeterOverflowQuint

/-! The fourth output ray of the arithmetic receiver starts a Quint
controller. The clock is shared by all effective counts. -/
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
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial.FourBit.Port

open LampStop.Quint

def host (w : List Bool) (j : Nat) (p q : Bool) (r : Int) (y : Row) :=
  mount w j p q (r+36) (Pin.prepare y (r+36) Pin.route)
def bit (w : List Bool) (j : Nat) (p q : Bool) := high (count w j) (p&&q)
def ready (w : List Bool) := event w+90

theorem delivered (w : List Bool) (j : Nat) (p q : Bool) (r : Int) (y : Row) :
    Pin.Inlet (run (host w j p q r y) (event w)) (r+36)
      (Pin.prepare y (r+36) Pin.route) (bit w j p q) := by
  have g := configured w j p q (r+36) (Pin.prepare y (r+36) Pin.route)
  dsimp only at g
  rw [g.1] at g
  exact g.2

theorem launch (w : List Bool) (j : Nat) (p q : Bool) (r : Int) (y : Row) :
    Fits (run (host w j p q r y) (ready w)) r (Quint.face r (branch (bit w j p q)) y) := by
  have g := Pin.convert (delivered w j p q r y)
  rw [←run_add,Int.add_sub_cancel] at g
  exact g

/-- A diagnostic change of just the transported pin. -/
def opposite (w : List Bool) (j : Nat) (p q : Bool) (r : Int) (y : Row) :=
  let z := run (host w j p q r y) (event w)
  HiddenTile.Relay.put z (r+36) (!(z (r+36)))

theorem redirected (w : List Bool) (j : Nat) (p q : Bool) (r : Int) (y : Row) :
    Fits (run (opposite w j p q r y) 90) r (Quint.face r (branch (!bit w j p q)) y) := by
  have e := delivered w j p q r y
  have b : Pin.Inlet (opposite w j p q r y) (r+36) (Pin.prepare y (r+36) Pin.route)
      (!bit w j p q) := by
    refine ⟨?_,fun i l => ?_⟩
    · simp [opposite,HiddenTile.Relay.put,e.1]
    rw [opposite,HiddenTile.Relay.put,if_neg (by omega)]
    exact e.2 _ l
  have g := Pin.convert b
  rw [Int.add_sub_cancel] at g
  exact g

/-- The common date precedes the eventual sum for every strictly positive value. -/
theorem pending (w : List Bool) (j : Nat) (p q : Bool)
    (h : bit w j p q=true) :
    ready w+522≤origin w+stamp (count w j) (p&&q) := by
  have f : 0<count w j+(p&&q).toNat := of_decide_eq_true h
  unfold ready event stamp
  omega

end Dial.FourBit.Port
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
