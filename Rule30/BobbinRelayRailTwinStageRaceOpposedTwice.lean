import Rule30.BobbinRelayRailTwinStageRaceOpposedBridgeGrid

/-!
A second adapter for the same 174-ray gate. After 15 inverse
rounds the rear flag distinguishes a starting value of one from
both zero and larger values. Its coordinate and observation time
do not use the value being tested.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Twice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


def bits : Nat :=
  0x30b0d7684d6d2c03bc4f56d9e5eedf70efe15171d0890498cefc7fae1f2f76fb877f0b0d7684d6d2c03bc4f5767926c22e3c18517911a6fe96586407adc4160149874224126204d4ca267ca4f503117c2a2e3fe53b4b11a6da3dd9e407aea6f0614971a81bfa633bf1feb87cbddbee1df

def tail := Rec.concat bits.testBit 898 Drain.base
def amount (i j : Nat) := Keep.result i j+265
def output (i j : Nat) := if j=1 then 0 else amount i j
def far (n : Nat) := n+5092

theorem cases3 (i j : Nat) :
    output i j=(if j=0 then 265 else if j=1 then 0 else i+265) := by
  by_cases t : j=0
  · subst j;rfl
  simp [output,amount,Keep.result,t]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Twice
