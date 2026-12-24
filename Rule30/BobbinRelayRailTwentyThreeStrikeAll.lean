import Rule30.BobbinRelayRailTwentyThreeStrikePacket

/-! Kernel calculation of the set of one-tick control tables. Each set bit represents a different gate on the operands as they stand at that tick. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike.Three
open RingScan Carry Shadow.Control Counter Fifteen Fifteen.Branch.Pick
open Fifteen.Branch.Pick.Short.Growth Fifteen.Branch.Pick.Short
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

set_option maxHeartbeats 65000000 in
set_option maxRecDepth 100000 in
theorem full : record 7993 false startBank=2^128-1 := by decide +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Strike.Three
