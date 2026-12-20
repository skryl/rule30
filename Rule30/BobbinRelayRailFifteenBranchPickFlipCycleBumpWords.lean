import Rule30.BobbinRelayRailFifteenBranchPickFlipCycle

/-! Aligned instruction retaining the same width, phase and pulse format. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 240000000
set_option maxRecDepth 16000

namespace Cycle.Bump

def bits := 0x1b3c9361171e0c28bc88d37f4b2c3203d6e20b00a4c3b061525c7fca7696234dfd2c03bc4f56d9e49b08b8ff94ed2c51a6bfa5961901eba9bc1854971d830a8b8ec1854971a81bfa58cefc7fadc416014971ff29da58a34db47bb3ca03d5b67926c22e3b0614971df
def plate : Tape := bits.testBit

theorem cycle : Restoring plate := by
  unfold Restoring
  decide +kernel

end Cycle.Bump

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip
