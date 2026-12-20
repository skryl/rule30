import Rule30.BobbinRelayRailTwinStageRace

/-! Marker inversion with the same width and gains as PLUS. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Swap
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 250000000
set_option maxRecDepth 16000

def bits : Nat := 0x18586bb426b69601de27abb3c80f570f949eaecf203d40c45f0a8b8efe15171d830a8b8ff94ed2c03bc4f5767926c22e3c18545c7830a4c3a1120931026bfa6204d6d2c469b68f767901eba9bc18525c760c2a2e3c18525c760
def stock : Tape := bits.testBit


end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Swap
