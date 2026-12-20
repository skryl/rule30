import Rule30.BobbinRelayRailTwinStageRaceOpposedDrainGrid

/-!
The same 534 bits follow the 174-bit gate in both cases.
The positive case restores the exact departure marker of the
countdown. The cleared case restores a prefix of the clock,
enough to guarantee the same initial rounds with no zero contact.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Bridge
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 8000


def bits : Nat :=
  0x30b0d7684d6d2c03bc4f5767926c22e3c18517911a6fe96586407adc4160149874224126204d4ca267ca03d5b882c02930e844824c409afe9633bf1feb87cbddbee1df

def tail := Rec.concat bits.testBit 534 Drain.base

def idle := pulse.take 11
def endpoint (b : Bool) := if b then idle else Drain.endMark

theorem steadyWord : Steady pulse pulse bits 534 := by apply steady <;> decide +kernel

theorem stable : Repeat.unscan pulse tail=tail := by
  rw [tail,Guard.Stable.preserve steadyWord,Drain.stable]

theorem cut (b : Bool) :
    (endpoint b).take 2=[if b then cold else hot,hot] := by cases b <;> rfl

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Bridge
