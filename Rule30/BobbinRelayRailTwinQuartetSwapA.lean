import Rule30.BobbinRelayRailTwinQuartetGate

/-! Swap on label A. Every listed alternative is checked. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.SwapA
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000

def part0 : Route := [
  ⟨8,8,(digits "200212100021221"),[digits "020212002"]⟩,
  ⟨5,6,(digits "002121210212020"),[digits "21212200"]⟩,
  ⟨4,4,(digits "120222121222212"),[digits "12212002"]⟩,
  ⟨1,2,(digits "222102122102210"),[digits "121212120"]⟩,
  ⟨4,5,(digits "020202020202210"),[digits "021202020"]⟩,
  ⟨4,3,(digits "210222102122102"),[digits "0212122120"]⟩,
  ⟨4,4,(digits "210020202020202"),[digits "12221212121",digits "122212121222"]⟩,
  ⟨3,4,(digits "202020200202210"),[digits "202120121202",digits "20212012121"]⟩,
  ⟨3,4,(digits "122121022221212"),[digits "120202020202"]⟩,
  ⟨4,5,pulse,[digits "02020202002"]⟩]

theorem part0_ok : valid pulse [digits "02020202002"]
    part0 (Op.bits .swap >>> 0) 10 pulse [digits "02020202002"]=true := by
  decide +kernel

theorem verified : Op.OK .swap .a := by
  refine ⟨part0,?_,rfl,rfl⟩
  exact part0_ok

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.SwapA
