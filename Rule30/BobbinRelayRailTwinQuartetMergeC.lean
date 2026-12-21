import Rule30.BobbinRelayRailTwinQuartetGate

/-! Merge on label C. Every listed alternative is checked. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.MergeC
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000

def part0 : Route := [
  ⟨6,5,(digits "212022222102210"),[digits "12121220202"]⟩,
  ⟨3,5,(digits "120202020202122"),[digits "0212201212"]⟩,
  ⟨3,3,(digits "021212121221200"),[digits "01212002122"]⟩,
  ⟨4,4,(digits "221210221212121"),[digits "20021221200"]⟩,
  ⟨5,5,(digits "102020202002022"),[digits "21200012120"]⟩,
  ⟨5,4,(digits "202022100202020"),[digits "122020212012"]⟩,
  ⟨4,3,(digits "021221022102221"),[digits "02122000212212"]⟩,
  ⟨2,4,(digits "212121221210222"),[digits "0202021212121200",digits "020202121212121"]⟩,
  ⟨4,5,(digits "102120202121212"),[digits "002020202122012"]⟩,
  ⟨5,6,(digits "212121212120200"),[digits "20122012212002"]⟩,
  ⟨4,3,(digits "121221210221212"),[digits "2020202020202020"]⟩,
  ⟨5,5,(digits "210221212121221"),[digits "120201220122000"]⟩]

theorem part0_ok : valid (digits "210221212121221") [digits "120201220122000"]
    part0 (Op.bits .merge >>> 0) 10 pulse [digits "020202122121",digits "020202122202"]=true := by
  decide +kernel

def part1 : Route := [
  ⟨4,5,(digits "121212102120202"),[digits "22020202020202"]⟩,
  ⟨5,4,(digits "200002020202221"),[digits "122012200121200"]⟩,
  ⟨5,8,(digits "022102212120221"),[digits "121212000202"]⟩,
  ⟨4,3,(digits "022102020000221"),[digits "1220021222020"]⟩,
  ⟨3,4,(digits "002121212121202"),[digits "22220212121200",digits "2222021212121"]⟩,
  ⟨3,6,(digits "212121021202021"),[digits "12002122120"]⟩,
  ⟨4,5,(digits "022212122221212"),[digits "02122020202"]⟩,
  ⟨3,4,(digits "120002210221022"),[digits "20202021220"]⟩,
  ⟨2,2,(digits "020202020020221"),[digits "1222121221212"]⟩,
  ⟨2,3,(digits "121021202000212"),[digits "2120200212212"]⟩,
  ⟨3,4,(digits "021210002122120"),[digits "0200212002122"]⟩,
  ⟨3,5,(digits "202122120021200"),[digits "121221212212"]⟩]

theorem part1_ok : valid (digits "202122120021200") [digits "121221212212"]
    part1 (Op.bits .merge >>> 74) 62 (digits "210221212121221") [digits "120201220122000"]=true := by
  decide +kernel

def part2 : Route := [
  ⟨4,4,(digits "221022120002210"),[digits "12220212121200",digits "1222021212121"]⟩,
  ⟨2,2,(digits "020221020202020"),[digits "122020202020202"]⟩,
  ⟨4,5,(digits "121212121202002"),[digits "02020200002122"]⟩,
  ⟨3,5,(digits "121021202021212"),[digits "2220122020202"]⟩,
  ⟨4,3,(digits "102222121212212"),[digits "21212201212002"]⟩,
  ⟨5,4,(digits "202020020221020"),[digits "020202020202122"]⟩,
  ⟨4,7,(digits "202002121212121"),[digits "222120012120"]⟩,
  ⟨2,2,(digits "122221212022212"),[digits "12002021221212"]⟩,
  ⟨4,4,(digits "121021202000212"),[digits "21202021212220"]⟩,
  ⟨3,4,(digits "021210002122120"),[digits "020020201220021",digits "020020201220121"]⟩,
  ⟨2,4,(digits "212210221022210"),[digits "22121212012201",digits "22121212012220"]⟩,
  ⟨2,3,(digits "121212212102222"),[digits "002122121212120",digits "002122121212121"]⟩]

theorem part2_ok : valid (digits "121212212102222") [digits "002122121212120",digits "002122121212121"]
    part2 (Op.bits .merge >>> 139) 115 (digits "202122120021200") [digits "121221212212"]=true := by
  decide +kernel

def part3 : Route := [
  ⟨2,2,(digits "120021210002122"),[digits "021212121212121200",digits "02121212121212121"]⟩,
  ⟨3,4,(digits "200202122120021"),[digits "20012120200121200",digits "20012120200121202"]⟩,
  ⟨2,3,(digits "121212121202002"),[digits "020012121212121212"]⟩,
  ⟨2,4,(digits "212022212122221"),[digits "01220122012201220"]⟩,
  ⟨3,3,(digits "212100221212022"),[digits "201220212212120202"]⟩,
  ⟨8,6,(digits "221022210212210"),[digits "20122000020201220"]⟩,
  ⟨4,6,(digits "221002020202020"),[digits "1212120021220212"]⟩,
  ⟨2,2,(digits "021212121021202"),[digits "020012122012121212"]⟩]

theorem part3_ok : valid (digits "021212121021202") [digits "020012122012121212"]
    part3 (Op.bits .merge >>> 202) 162 (digits "121212212102222") [digits "002122121212120",digits "002122121212121"]=true := by
  decide +kernel

theorem verified : Op.OK .merge .c := by
  refine ⟨part0++(part1++(part2++(part3))),?_,rfl,rfl⟩
  exact join part0_ok (join part1_ok (join part2_ok (part3_ok)))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.MergeC
