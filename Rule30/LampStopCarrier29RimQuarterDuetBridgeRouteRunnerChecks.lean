import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerDirect
import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteGuard

/-! All quiet phases of the strips in the repeating
program exclude the local depletion word, including across every seam. -/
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
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product

def Protected (w m p q : Nat) := ∀i : Fin 29,
  checked (phaseAt w p i.val) m (p+i.val) (q+i.val)

theorem useSafe : Protected Pair.Op.use.start 481 0 4 := by
  unfold Protected checked Tile.Mark.clear Tile.Negative.clear
  decide +kernel

theorem releaseSafe : Protected Pair.Op.release.start 199 0 1 := by
  unfold Protected checked Tile.Mark.clear Tile.Negative.clear
  decide +kernel

theorem writeSafe (b : Bool) : Protected (Logic.plate b) 763 0 7 := by
  cases b <;> unfold Protected checked Tile.Mark.clear Tile.Negative.clear <;> decide +kernel

theorem pilotSafe : Protected (Pilot.plate true) 645 0 5 := by
  unfold Protected checked Tile.Mark.clear Tile.Negative.clear
  decide +kernel

theorem firstSafe : Protected (Carrier29.word false 0) 715 0 5 := by
  unfold Protected checked Tile.Mark.clear Tile.Negative.clear
  decide +kernel

theorem secondSafe : Protected (Carrier29.word false 5) 715 5 10 := by
  unfold Protected checked Tile.Mark.clear Tile.Negative.clear
  decide +kernel

end Product

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
