import Rule30.BobbinRelayRailTwinQuartetGate

/-! Merge on label B. Every listed alternative is checked. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.MergeB
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000

def part0 : Route := [
  ⟨0,1,(digits "122102210222102"),[digits "021202020012201220"]⟩,
  ⟨4,4,(digits "212022222102210"),[digits "1212122120121202020"]⟩,
  ⟨4,6,(digits "022102210221212"),[digits "20212200212122120"]⟩,
  ⟨3,3,(digits "020202020212100"),[digits "020200212012120202"]⟩,
  ⟨4,3,(digits "120200212121212"),[digits "1222021220021212212"]⟩,
  ⟨5,5,(digits "221022102221021"),[digits "121222202122121212"]⟩,
  ⟨5,5,(digits "102212000221022"),[digits "21220122002120202"]⟩,
  ⟨6,5,(digits "021212102120200"),[digits "2121212120200202"]⟩,
  ⟨3,4,(digits "212002121000212"),[digits "0202120122012212"]⟩,
  ⟨3,5,(digits "120020212212002"),[digits "020021220012120"]⟩,
  ⟨5,4,(digits "212212002121000"),[digits "0201220202122212"]⟩,
  ⟨5,5,(digits "002121000212212"),[digits "0202001220122012"]⟩]

theorem part0_ok : valid (digits "002121000212212") [digits "0202001220122012"]
    part0 (Op.bits .merge >>> 0) 10 pulse [digits "020012122012121212"]=true := by
  decide +kernel

def part1 : Route := [
  ⟨3,3,(digits "100202020202022"),[digits "122120020212121212"]⟩,
  ⟨5,5,(digits "212002120020212"),[digits "02121220121200202"]⟩,
  ⟨4,7,(digits "212120021221210"),[digits "22012122120202"]⟩,
  ⟨5,5,(digits "121002020200202"),[digits "12200212122012"]⟩,
  ⟨5,5,(digits "202022212121021"),[digits "00021222021220"]⟩,
  ⟨5,7,(digits "212121021202021"),[digits "12121212220"]⟩,
  ⟨4,5,(digits "022212122221212"),[digits "02121222020"]⟩,
  ⟨4,4,(digits "210002122120021"),[digits "12202020200"]⟩,
  ⟨5,5,(digits "121021202000212"),[digits "21212212002"]⟩,
  ⟨6,7,(digits "221020202020020"),[digits "0121202002"]⟩,
  ⟨4,5,(digits "212121202002121"),[digits "200122021202",digits "20012202121"]⟩,
  ⟨2,2,(digits "022212122221212"),[digits "12201212121212"]⟩]

theorem part1_ok : valid (digits "022212122221212") [digits "12201212121212"]
    part1 (Op.bits .merge >>> 71) 60 (digits "002121000212212") [digits "0202001220122012"]=true := by
  decide +kernel

def part2 : Route := [
  ⟨4,5,(digits "000212121021202"),[digits "2121220002020"]⟩,
  ⟨6,5,(digits "020020221020202"),[digits "1222012212002"]⟩,
  ⟨5,4,(digits "002020202020221"),[digits "12220200202020"]⟩,
  ⟨4,5,(digits "221022210212210"),[digits "0121202020202"]⟩,
  ⟨5,7,(digits "120002210221022"),[digits "212012212002",digits "21201221201"]⟩,
  ⟨4,3,(digits "122120021200202"),[digits "2021201220122"]⟩,
  ⟨3,4,(digits "020221002020202"),[digits "1221202020202"]⟩,
  ⟨3,5,(digits "221020202020020"),[digits "012200212020"]⟩,
  ⟨6,6,(digits "221022120002210"),[digits "12020202120"]⟩,
  ⟨3,3,(digits "210212210221022"),[digits "121212120202"]⟩,
  ⟨5,6,(digits "210221022120002"),[digits "2020122012"]⟩,
  ⟨2,2,(digits "020020221020202"),[digits "12222012212"]⟩]

theorem part2_ok : valid (digits "020020221020202") [digits "12222012212"]
    part2 (Op.bits .merge >>> 147) 120 (digits "022212122221212") [digits "12201212121212"]=true := by
  decide +kernel

def part3 : Route := [
  ⟨4,4,(digits "002121212121202"),[digits "20012121200"]⟩,
  ⟨4,4,(digits "202020020221020"),[digits "202120121202",digits "20212012121"]⟩,
  ⟨3,4,(digits "212102222121212"),[digits "120202020202"]⟩,
  ⟨4,5,(digits "021212121021202"),[digits "02020202002"]⟩]

theorem part3_ok : valid (digits "021212121021202") [digits "02020202002"]
    part3 (Op.bits .merge >>> 221) 175 (digits "020020221020202") [digits "12222012212"]=true := by
  decide +kernel

theorem verified : Op.OK .merge .b := by
  refine ⟨part0++(part1++(part2++(part3))),?_,rfl,rfl⟩
  exact join part0_ok (join part1_ok (join part2_ok (part3_ok)))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.MergeB
