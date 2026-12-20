import Rule30.BobbinRelayRailFifteenBranchPickFlipCycle

/-! Aligned instruction retaining the same width, phase and pulse format. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 240000000
set_option maxRecDepth 16000

namespace Cycle.Hold

def bits := 0x1b3c9361171e0c28bc88d37f4b2c3203d6e20b00a4c3b061525c7fca7696204d7f4b1469b68f767926c22e3b061525c7fca769601de27abb3c9361171d830a2f2234d7f4b2c3203d5b882c0292e3b061525c7830a92e3a1120931469a9944cf9407ab7105805261df
def plate : Tape := bits.testBit

theorem cycle : Restoring plate := by
  unfold Restoring
  decide +kernel

end Cycle.Hold

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip
