import Rule30.GridRevisitClockRailParity
import Rule30.BobbinRelayRailTwinStageRaceOpposedBranch

/-!
The second counter controls the parity register without erasing
the first. The 520-ray extension rotates the pulse clock and
exposes a cold vs hot pair one tick before a shared 145-ray gate.
The gate carries both possible pulse schedules for the full count.
-/
namespace Rule30.Grid.Revisit.ClockRail.Parity.Cross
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


def extension : Nat := 0xd2c409ada588d35b4b1469ada588d35fd2c469b68f767949eadc416014971e0c2c35da135b4b00ef13d5d9e49b08b8e844824c409afe9633bf1feb87cbddbee1df

def gate (b : Bool) : Nat :=
  if b then 0x18586bb426b69601de27abb3c9361171e0c29
  else 0x18586bb426b69601de27abb3c9361171e0c2a

def sourceClock := digits "021212121021202"
def gateClock := digits "212121210212020"
def lead := digits "122120202"
def incoming := digits "0212121210212020212121210212020212121210212020212121210212020212121210212020"

theorem fixed : Steady pulse sourceClock extension 520 :=
  steady (by decide +kernel) (by decide +kernel)

theorem stable (b : Bool) : Steady gateClock pulse (gate b) 145 := by
  apply steady <;> cases b <;> decide +kernel

end Rule30.Grid.Revisit.ClockRail.Parity.Cross
