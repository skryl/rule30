import Rule30.BobbinRelayRailTwinQuartetGate

/-! Swap on label D. Every listed alternative is checked. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.SwapD
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000

def part0 : Route := [
  ⟨6,6,(digits "020202210020202"),[digits "1222021221212002"]⟩,
  ⟨5,7,(digits "002021221200212"),[digits "12121212212012"]⟩,
  ⟨3,3,(digits "202020202210020"),[digits "120121212121222"]⟩,
  ⟨4,4,(digits "222102122102210"),[digits "1200212212002122"]⟩,
  ⟨3,4,(digits "021212121212020"),[digits "020012121212121200",digits "02001212121212121"]⟩,
  ⟨2,4,(digits "212120222121222"),[digits "01220122012201220"]⟩,
  ⟨3,3,(digits "222121002212120"),[digits "201220212212120202"]⟩,
  ⟨8,6,(digits "102210222102122"),[digits "20122000020201220"]⟩,
  ⟨4,6,(digits "202210020202020"),[digits "1212120021220212"]⟩,
  ⟨2,2,pulse,[digits "020012122012121212"]⟩]

theorem part0_ok : valid pulse [digits "020012122012121212"]
    part0 (Op.bits .swap >>> 0) 10 pulse [digits "020012202121221212"]=true := by
  decide +kernel

theorem verified : Op.OK .swap .d := by
  refine ⟨part0,?_,rfl,rfl⟩
  exact part0_ok

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.SwapD
