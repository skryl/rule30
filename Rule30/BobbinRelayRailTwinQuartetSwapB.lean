import Rule30.BobbinRelayRailTwinQuartetGate

/-! Swap on label B. Every listed alternative is checked. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.SwapB
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000

def part0 : Route := [
  ⟨3,4,(digits "121210212020002"),[digits "21202000020201222"]⟩,
  ⟨3,4,(digits "200212100021221"),[digits "02002122220122012"]⟩,
  ⟨2,4,(digits "102122102210222"),[digits "22120021202021221",digits "22120021202021222"]⟩,
  ⟨4,4,(digits "202020202210020"),[digits "12002020200012120"]⟩,
  ⟨4,4,(digits "222102122102210"),[digits "120122201220200212"]⟩,
  ⟨3,4,(digits "021212121212020"),[digits "020202020020212212"]⟩,
  ⟨4,5,(digits "020200202210202"),[digits "121221200202020202"]⟩,
  ⟨3,3,(digits "121022221212122"),[digits "21212201220200202020"]⟩,
  ⟨4,4,(digits "212121210212020"),[digits "12121212121212020202"]⟩,
  ⟨3,3,(digits "210212020002121"),[digits "122000202012222012212"]⟩,
  ⟨5,6,pulse,[digits "020012202121221212"]⟩]

theorem part0_ok : valid pulse [digits "020012202121221212"]
    part0 (Op.bits .swap >>> 0) 10 pulse [digits "020012122012121212"]=true := by
  decide +kernel

theorem verified : Op.OK .swap .b := by
  refine ⟨part0,?_,rfl,rfl⟩
  exact part0_ok

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.SwapB
