import Rule30.BobbinRelayRailTwinStageRace

/-! Two equal-width zero-test commands. Each preserves the count and selects its own next marker. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 250000000
set_option maxRecDepth 16000

def clearBits : Nat := 0x6161aed09afe96204d4ca267ca4f5767901eb87cbddbee1df
def clear : Tape := clearBits.testBit

def setBits : Nat := 0x6161aed09ada5807789eaecf203d70f949eadb3ca4f503117
def set : Tape := setBits.testBit


end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
