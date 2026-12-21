import Rule30.BobbinRelayRailTwinQuartetGate

/-! Merge on label D. Every listed alternative is checked. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.MergeD
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000

def part0 : Route := [
  ⟨5,4,(digits "222120000202020"),[digits "121212000122012120"]⟩,
  ⟨5,7,(digits "022102210221212"),[digits "2021212121202020"]⟩,
  ⟨5,4,(digits "212002122102222"),[digits "12212020202020202"]⟩,
  ⟨6,5,(digits "212222121202221"),[digits "00202012200212212"]⟩,
  ⟨5,5,(digits "121221210222212"),[digits "02122202121212012"]⟩,
  ⟨7,5,(digits "020212212002120"),[digits "20212212122201220"]⟩,
  ⟨4,5,(digits "022102212000221"),[digits "21212120021220212"]⟩,
  ⟨4,6,(digits "120020212212002"),[digits "020202120122212"]⟩,
  ⟨4,4,(digits "221022102212000"),[digits "12120121202001212"]⟩,
  ⟨2,2,(digits "121221210221212"),[digits "202120200020212212"]⟩,
  ⟨4,4,(digits "120202121212102"),[digits "1220212212012201220"]⟩,
  ⟨4,5,(digits "222121202221212"),[digits "012121200202001220"]⟩]

theorem part0_ok : valid (digits "222121202221212") [digits "012121200202001220"]
    part0 (Op.bits .merge >>> 0) 10 pulse [digits "020012202121221212"]=true := by
  decide +kernel

def part1 : Route := [
  ⟨4,4,(digits "020002212122102"),[digits "1200212212020012201",digits "1200212212020012202"]⟩,
  ⟨5,8,(digits "121212122102212"),[digits "121212121212122"]⟩,
  ⟨3,2,(digits "212221022100221"),[digits "02020122212122012"]⟩,
  ⟨4,5,(digits "202022212121021"),[digits "01220001220012120"]⟩,
  ⟨5,8,(digits "212121021202021"),[digits "02122120122202"]⟩,
  ⟨3,3,(digits "120021210002122"),[digits "202001220122020"]⟩,
  ⟨4,5,(digits "120002210221022"),[digits "21212212122120"]⟩,
  ⟨6,5,(digits "121021202000212"),[digits "21212121212202"]⟩,
  ⟨4,5,(digits "212122221212022"),[digits "20121221212212"]⟩,
  ⟨6,7,(digits "212121202002121"),[digits "201212002020"]⟩,
  ⟨3,2,(digits "021202021212121"),[digits "021212212121212"]⟩,
  ⟨5,6,(digits "121212121202002"),[digits "01222012201212"]⟩]

theorem part1_ok : valid (digits "121212121202002") [digits "01222012201212"]
    part1 (Op.bits .merge >>> 79) 66 (digits "222121202221212") [digits "012121200202001220"]=true := by
  decide +kernel

def part2 : Route := [
  ⟨3,3,(digits "121021202021212"),[digits "020000212220212"]⟩,
  ⟨5,5,(digits "002121212121202"),[digits "20012201220002"]⟩,
  ⟨5,5,(digits "221022210212210"),[digits "01212121212200"]⟩,
  ⟨4,6,(digits "221002020202020"),[digits "122220122202"]⟩,
  ⟨3,3,(digits "020202020020221"),[digits "12201212020202",digits "1220121202021"]⟩,
  ⟨2,3,(digits "121021202000212"),[digits "21212121212202",digits "2121212121221"]⟩,
  ⟨5,6,(digits "202021212121021"),[digits "002021212120"]⟩,
  ⟨3,4,(digits "212121021202000"),[digits "212122020202",digits "2121220202122"]⟩,
  ⟨4,4,(digits "022212122221212"),[digits "122120122201",digits "1221201222121"]⟩,
  ⟨5,6,(digits "222121212212102"),[digits "02002020202"]⟩,
  ⟨4,3,(digits "121021202021212"),[digits "0200002122202"]⟩,
  ⟨5,5,(digits "002121212121202"),[digits "2001220122000"]⟩]

theorem part2_ok : valid (digits "002121212121202") [digits "2001220122000"]
    part2 (Op.bits .merge >>> 155) 126 (digits "121212121202002") [digits "01222012201212"]=true := by
  decide +kernel

def part3 : Route := [
  ⟨4,4,(digits "202020020221020"),[digits "2021212122202"]⟩,
  ⟨4,7,(digits "202002121212121"),[digits "2000202002"]⟩,
  ⟨3,2,(digits "021212121021202"),[digits "020202122121",digits "020202122202"]⟩]

theorem part3_ok : valid (digits "021212121021202") [digits "020202122121",digits "020202122202"]
    part3 (Op.bits .merge >>> 227) 179 (digits "002121212121202") [digits "2001220122000"]=true := by
  decide +kernel

theorem verified : Op.OK .merge .d := by
  refine ⟨part0++(part1++(part2++(part3))),?_,rfl,rfl⟩
  exact join part0_ok (join part1_ok (join part2_ok (part3_ok)))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.MergeD
