import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerQuadDrive

/-! Scope of the quiet reset constraint. When a
suffix is reset by one complete clock period, the post-arrival
western trajectory through the guaranteed pulse cannot tell the
difference between any two incoming counts, apart from their dates. -/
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
set_option maxRecDepth 1900
set_option maxHeartbeats 1500000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Balance
open Rearm (Machine West)
variable {x y : Row} {s : RingScan.Tape} {n k m : Nat}

theorem atContact (h : Machine x n k s) (f : roll 0 s=s) :
    West (frame x (29*k)) n=s := by
  have z := h.live
  rw [show 29*k=29*k+29*0 by omega] at z
  exact (Rearm.common h.space z (s:=s) (by rw [fixedPeriods f];exact h.west)).west

theorem contactLimit (h : Machine x n k s) (g : Machine y n m s) (f : roll 0 s=s) :
    Tile.Trail (frame x (29*k)) (frame y (29*m)) n pulse.length :=
  Tile.agreement ((atContact h f).trans (atContact g f).symm) h.space h.live.active g.live.active

end Product.Balance

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
