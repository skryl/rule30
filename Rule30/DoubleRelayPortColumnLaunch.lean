import Rule30.DoubleRelayPortColumnResult
import Rule30.DoubleRelayPortChoice

/-! A common setup program selects the two starting tapes at one pin.
The raw temporal word remains valid during that additional pass. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Column
open Two.Feedback Control Routing.Op Ruler
set_option Elab.async false

open PeriodTest
open Beat (trace)
set_option maxRecDepth 8192
set_option exponentiation.threshold 2048
set_option maxHeartbeats 12000000

def initSeed : Nat := 0x6c62978613dafeadfde6d724326d89ce3329da913d3400ca836bdf8900996a6fd7cb7e9b247e8cb86e91b2c0a38187c3ffae6bd22d0772ac7fd9d6554bd76d14bb92df3886d1fd25af7fddcb2e80043b5dadade12fa23507527a178a1727d72ffe2b3f62fbecd6eb32d72ca42bcee8b6417ed43ca93c179e7f695d6c22dbd6c3eb8d27670a30d6738265e3f5ce361f709beae7a789d4d52f7bbe623a405ab6c3e64c0ab357cb6dd62b35dfb6511dbab52fa52bbe5f40545135332c31c8683de08ff76c28d7555b5e005cb2e2e4c0e
def initBits : Nat := 0xa1a3403bdcd6700bd786d3afd8853fcd66c741178f8d5f1c49ef4a955cfc6f7c57282b49ed39ea31e68982eb3e95ead7d3a6f76012452afc555c9fa844b9af0753c20ce05ec9214ef195e529deca7fb4db4a16129abe7b10c3042cbdb559274920e9adb7d1ff7e61043c88acc938cf04da1b059f8e69c7b99a8fed2f42bf1369950c662dc67dae4af50a49

private theorem verifiedInit :
    Beat.verify 17 112722 (keys (table Relay.load)) initSeed=true ∧
    Beat.trail initSeed 1118 1118=initBits := by decide +kernel

private theorem cleanInit : PeriodTest.Clean initBits := by
  constructor <;> decide +kernel

theorem setupChecked (a : Phase) : Checked (setup a) := by
  rintro (_|i)
  · rw [setup]
    exact ⟨_,tested (by rw [table];exact Five.Device.cost_map _) verifiedInit.1 verifiedInit.2 cleanInit⟩
  rw [setup]
  exact checked a i

theorem launchReport (a : Phase) (b : Bool) (t : Nat) :
    complete (trace (launch a b)) t ↔ ∃ u,t=u+142 ∧ emptyAlarm.fires (run (launch a b) u) := by
  rw [complete]
  change 10≤t ∧ Beat.alarm _ (t-10) ↔ _
  rw [launch,(setupChecked _).events]
  have law := Flash.live (setupCost a) (by decide) (initialBit b) 0
  constructor
  · rintro ⟨e,i,d,z⟩
    exact ⟨6566*i+1118,by omega,(law _).mpr ⟨i,rfl,z⟩⟩
  rintro ⟨u,d,h⟩
  obtain ⟨i,w,z⟩ := (law u).mp h
  change u=6566*i+1118 at w
  exact ⟨by omega,i,by omega,z⟩

theorem onePin (b : Bool) (t : Nat) :
    complete (trace ((launchCode 1).row [b])) t ↔ b=true ∧ ∃ n,t=14392+6566*n := by
  rw [launchRow,launchReport]
  simp only [launchExhaustion]
  constructor
  · rintro ⟨u,d,h,n,v⟩
    exact ⟨h,n,by omega⟩
  rintro ⟨h,n,v⟩
  exact ⟨6566*n+14250,by omega,h,n,rfl⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Relay.Column
