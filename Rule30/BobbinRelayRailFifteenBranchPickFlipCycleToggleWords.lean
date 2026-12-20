import Rule30.BobbinRelayRailFifteenBranchPickFlipCycle

/-! Aligned instruction retaining the same width, phase and pulse format. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 240000000
set_option maxRecDepth 16000

namespace Cycle.Toggle

def bits := 0x1b3c9361171e0c28bc88d37f4b2c3203d6e20b00a4c3b061525c7fca769601de27ab6cf280f5767926c22e3b06145e4469afe96586407abb3cbddbee1d0890498a34d7f4b00ef13d40c45f0a92e3fe53b4b1469b68f7679407ab6cf2f76fb8760c292e3b0615171df
def plate : Tape := bits.testBit

theorem cycle : Restoring plate := by
  unfold Restoring
  decide +kernel

end Cycle.Toggle

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip
