import Rule30.BobbinRelayRailTwinStageTurn

/-! Two matched widths with opposite effects on the speed of a live front marker. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 250000000
set_option maxRecDepth 16000

def plusBits : Nat := 0x18586bb426b69601de27abb3c9361171e0c292e3bf8545c7830a4b8ff94ed2c469ada588d35fd2c469b68f767926c22e3c18545c7830a4c3a1120931026bfa6204d6d2c469b68f767901eba9bc18525c760c2a2e3c18525c760
def plus : Tape := plusBits.testBit

def minusBits : Nat := 0x18586bb426b69601de27abb3c80f570f949eaecf203d40c45f0a8b8efe15171d830a8b8ff94ed2c03bc4f5767949eaecf203d6e20b00a4c3b06149877f0a8b8ff94ed2c469b68f767901eadb3ca4f5767901eadb3cbddbee1df
def minus : Tape := minusBits.testBit


end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race
