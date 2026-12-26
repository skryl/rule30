import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerLoop

/-! A data-independent phase correction for an all-time
dock. At most 34 neutral input slots suffice for any output script. -/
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

def offset (n t : Nat) := Sensor.position n t

theorem variation (n t : Nat) :
    offset n t= -10*(↑t:Int)-↑n-1794+↑((t+6)%10) := by
  unfold offset Sensor.position Dock.port Dock.size HiddenTile.Turn.origin
    HiddenTile.Turn.port HiddenTile.Buffer.center
  omega

/-- First align modulo five. A further multiple of five slots
keeps the dock rounding residue fixed. -/
def startPad (n t : Nat) := (2*(n+1794+5-(t+6)%5))%5
def align (n t : Nat) :=
  let a := startPad n t
  let x := offset (n+715*a) (t+488*a)
  a+5*((-3*(x/5))%7).toNat

theorem alignment (n t : Nat) :
    align n t≤34 ∧ offset (n+715*align n t) (t+488*align n t)%35=0 := by
  let a := startPad n t
  let x := offset (n+715*a) (t+488*a)
  have small : a<5 := by unfold a startPad;omega
  have fit : x%5=0 := by
    unfold x
    rw [variation]
    unfold a startPad
    omega
  have same (b : Nat) :
      offset (n+715*(a+5*b)) (t+488*(a+5*b))=x-27975*↑b := by
    unfold x
    rw [variation,variation]
    omega
  let b := ((-3*(x/5))%7).toNat
  change a+5*b≤34 ∧ offset (n+715*(a+5*b)) (t+488*(a+5*b))%35=0
  rw [same]
  unfold b
  omega

end Feedback

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
