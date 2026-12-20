import Rule30.BobbinRelayRailFifteenBranchPickFlipChunks

/-! One plate retains an independent marker bit while adding to a counter. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 240000000
set_option maxRecDepth 16000

namespace Cycle

def bits := 0x1b3c9361171e0c28bc88d37f4b2c3203d6e20b00a4c3b061525c7fca7696204d7f4b1469b68f767926c22e3b06145e4469b68f76797bb7dc3b06161aed09a9944cf9407aea6f0615171d0890498a34d7f4b1469b68f7679407ab6cf2f76fb8760c292e3b0615171df
def plate : Tape := bits.testBit
def lead : Trace := digits "12121210212"
def wing : Trace := digits "121212102120202"

theorem cycle : walk pulse plate 833=wing ∧
    ∀ j : Fin 833,fillTrace pulse plate j.val=plate j.val := by
  decide +kernel

end Cycle

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip
