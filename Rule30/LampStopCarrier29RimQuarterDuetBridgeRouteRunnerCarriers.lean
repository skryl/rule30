import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerRoll

/-! The quiet-period reset checks for each component of the arithmetic instruction. -/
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
set_option maxHeartbeats 22000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product
theorem usePass : Pass Pair.Op.use.start 481 0 4 := by
  constructor <;> decide +kernel

theorem releasePass : Pass Pair.Op.release.start 199 0 1 := by
  constructor <;> decide +kernel

theorem pilotPass : Pass (Pilot.plate true) 645 0 5 := by
  constructor <;> decide +kernel

theorem firstPass : Pass (Carrier29.word false 0) 715 0 5 := by
  constructor <;> decide +kernel

theorem secondPass : Pass (Carrier29.word false 5) 715 5 10 := by
  constructor <;> decide +kernel

end Product

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
