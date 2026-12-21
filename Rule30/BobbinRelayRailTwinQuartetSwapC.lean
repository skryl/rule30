import Rule30.BobbinRelayRailTwinQuartetGate

/-! Swap on label C. Every listed alternative is checked. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.SwapC
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000

def part0 : Route := [
  ⟨5,6,(digits "121212020021212"),[digits "2012201220"]⟩,
  ⟨4,5,(digits "202210202020200"),[digits "0122020202"]⟩,
  ⟨4,5,(digits "212121212020021"),[digits "201212002"]⟩,
  ⟨5,4,(digits "222102122102210"),[digits "1212122012"]⟩,
  ⟨2,4,(digits "022221212122121"),[digits "0200202020"]⟩,
  ⟨4,3,(digits "121210212020212"),[digits "02000021221",digits "020000212220"]⟩,
  ⟨3,3,(digits "212020002121210"),[digits "12201212121200",digits "1220121212121"]⟩,
  ⟨5,5,(digits "212121210212020"),[digits "121222212001",digits "1212222120021"]⟩,
  ⟨5,8,(digits "212020021212121"),[digits "2000202002",digits "200020201"]⟩,
  ⟨3,2,pulse,[digits "020202122121",digits "020202122202"]⟩]

theorem part0_ok : valid pulse [digits "020202122121",digits "020202122202"]
    part0 (Op.bits .swap >>> 0) 10 pulse [digits "020202122121",digits "020202122202"]=true := by
  decide +kernel

theorem verified : Op.OK .swap .c := by
  refine ⟨part0,?_,rfl,rfl⟩
  exact part0_ok

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.SwapC
