import Rule30.BobbinRelayRailTwinStageRun

/-!
The rear flag selects a single loss of the accumulated front count.
The incoming history is sampled at the same cut for each use. The window
supplied 26 ticks earlier is independent of the flag and both counts.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Latch
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


def active := digits "02021212121002020200202212121210212121"
def sleep := pulse ++ Stage.rear true
def special := Stage.bits ^^^ 0x6254c736
def common := (pulse ++ pulse).take 26
def program := Repeat.unscan common Stage.bits.testBit
def history (j : Nat) (b : Bool) := if b then sleep else train pulse active j
def fire (j : Nat) (b : Bool) := (!b) && (j == 0)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Latch
