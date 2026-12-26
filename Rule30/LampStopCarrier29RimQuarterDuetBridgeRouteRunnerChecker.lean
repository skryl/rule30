import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerResetLimit

/-! A 589-ray converter from the 29-tick carrier to
an alternating output. The converter retains its internal phase
for 58 ticks. The arriving count can therefore change its result. -/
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
set_option maxRecDepth 8500
set_option maxHeartbeats 12000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
def converter : Nat := 0x155419b35865cc15cf2d719ea276acb02c34b77226823646665fd54c9434afb15ea234b2dc6e9b20c635a0eb1c0a3406004374d8ac8cd3af0dcb3d6e36be970df1fbe6505d61a83c71c8
def turn (i : Nat) := if i%2=0 then hot else warm
def wave (t : Nat) := (List.range t).map turn
def active (a : Bool) := if a then Pick.digits "20002" else Pick.digits "00020"
def age (a : Bool) := 453+52*a.toNat
def entry (a : Bool) := Rearm.carrier 0 (29*a.toNat) ++ stage 2
def exitWord (a : Bool) := wave (age a) ++ active a
def date (k : Nat) := 58*(k/2)+age (decide (k%2=1))
def stock (s : RingScan.Tape) := Rec.concat converter.testBit 589 s
def source (s : RingScan.Tape) := Pilot.pad (stock s)

theorem cycle : phaseAt converter 0 58%2^589=converter := by decide +kernel
theorem different : phaseAt converter 0 29%2^589≠converter := by decide +kernel
theorem smooth : emit 589 (Rearm.carrier 0 58) converter=wave 58 := by decide +kernel
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
