import Rule30.GridRevisitClockRailParityCrossDrainStock

/-!
The two possible receiving words differ only on the first pair.
Both return the same live marker. They differ by a complete period
in the other direction.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Cross.Drain
open RingScan Carry
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Race Growth
open Shadow.Control
open Counter (Window)
open Guard.Stable (segment)
set_option maxHeartbeats 4400000
set_option maxRecDepth 7000
set_option Elab.async false
set_option maxHeartbeats 250000000
set_option maxRecDepth 16000


def bits (b : Bool) : Nat :=
  if b then 0x80f5d4de0c292e35037f4c677e3fd70f97bb7dc3b061525c6a06fe98cefc7fae1f280f56e20b00a4c3a1120931026a65133e527a8188be1525c74224126204d6d2c677e3fd6e20b00a4b8ec18517911a6bfa588d36d1eecf24d845c7830a2f2234dfd2cb0c80f56d9e407a8188be161aed09afe96204d7f4b2c3203d6e20b00a4c3a1120931026a65133e527a8188be15171ff29da588d3532899f2f76fb8760c2a4b8d40dfd319df8ff5b67901eae1f280f5d4de0c29
  else 0x80f5d4de0c292e35037f4c677e3fd70f97bb7dc3b061525c6a06fe98cefc7fae1f280f56e20b00a4c3a1120931026a65133e527a8188be1525c74224126204d6d2c677e3fd6e20b00a4b8ec18517911a6bfa588d36d1eecf24d845c7830a2f2234dfd2cb0c80f56d9e407a8188be161aed09afe96204d7f4b2c3203d6e20b00a4c3a1120931026a65133e527a8188be15171ff29da588d3532899f2f76fb8760c2a4b8d40dfd319df8ff5b67901eae1f280f5d4de0c2a

def terminal := digits "212102120202121"
def residual := digits "21210212"
def trailer := residual ++ Turn.endMark

theorem steadyBits (b : Bool) : Steady gateClock terminal (bits b) 1461 := by
  apply steady <;> cases b <;> decide +kernel

end Rule30.Grid.Revisit.ClockRail.Parity.Cross.Drain
