import Rule30.GridRevisitClockRailParity

/-!
All eight records leave the incoming
pulse phase unchanged during idle operation.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000

set_option maxHeartbeats 18000000 in
theorem stable (o : Op) : Steady pulse pulse o.bits 905 := by
  cases o <;> apply steady <;> decide +kernel

end Rule30.Grid.Revisit.ClockRail.Parity
