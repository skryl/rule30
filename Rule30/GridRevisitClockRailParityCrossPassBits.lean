import Rule30.GridRevisitClockRailParityCrossPassStock

/-!
The two possible receiving words differ only on the first pair.
Both return the same live marker. They differ by a complete period
in the other direction.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Cross.Pass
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
  if b then 0x14971a81bfa633bf1feb87cbddbee1dfc2c35da135fd2c677e3fd70f949eadc416014971a81bfa58a34db47bb3ca03d5d9e49b08b8ff94ed2c469b68f7679407abb3cbddbee1d0890498a34d7f4c51a6da3dd9e407aea6f0614971a81bfa633bf1feb87cbddbee1dfc2c35da135fd31469b68f7679407ab6cf2f76fb8760c29
  else 0x14971a81bfa633bf1feb87cbddbee1dfc2c35da135fd2c677e3fd70f949eadc416014971a81bfa58a34db47bb3ca03d5d9e49b08b8ff94ed2c469b68f7679407abb3cbddbee1d0890498a34d7f4c51a6da3dd9e407aea6f0614971a81bfa633bf1feb87cbddbee1dfc2c35da135fd31469b68f7679407ab6cf2f76fb8760c2a

def terminal := digits "210212020212121"
def residual := digits "210212"
def trailer := residual ++ Turn.endMark

theorem steadyBits (b : Bool) : Steady gateClock terminal (bits b) 1018 := by
  apply steady <;> cases b <;> decide +kernel

end Rule30.Grid.Revisit.ClockRail.Parity.Cross.Pass
