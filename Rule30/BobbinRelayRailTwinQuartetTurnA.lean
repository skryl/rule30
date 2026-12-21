import Rule30.BobbinRelayRailTwinQuartetGate

/-! Turn on label A. Every listed alternative is checked. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.TurnA
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000

def part0 : Route := [
  ⟨3,3,(digits "210202000221212"),[digits "2122012121201",digits "2122012121202"]⟩,
  ⟨4,5,(digits "202121212221020"),[digits "20202122221",digits "202021222220"]⟩,
  ⟨5,5,(digits "021212121221200"),[digits "01212012201",digits "012120122020"]⟩,
  ⟨2,3,(digits "202221212002121"),[digits "12020212201",digits "120202122020"]⟩,
  ⟨4,3,(digits "121000212212002"),[digits "2012120121200",digits "2012120121202"]⟩,
  ⟨5,5,(digits "212102120200021"),[digits "2122012120002",digits "212201212002"]⟩,
  ⟨3,3,(digits "002121000212212"),[digits "12120021221212"]⟩,
  ⟨3,3,(digits "020212212002120"),[digits "202122212002122"]⟩,
  ⟨4,5,(digits "022102212000221"),[digits "21212220212202"]⟩,
  ⟨3,5,(digits "221021221022102"),[digits "2120122012212"]⟩,
  ⟨4,4,(digits "202020202022100"),[digits "12212122201220",digits "12212122201221"]⟩,
  ⟨3,3,(digits "202002022102020"),[digits "121212020202020"]⟩]

theorem part0_ok : valid (digits "202002022102020") [digits "121212020202020"]
    part0 (Op.bits .turn >>> 0) 10 pulse [digits "02020202002"]=true := by
  decide +kernel

def part1 : Route := [
  ⟨3,3,(digits "002121212002210"),[digits "1212020212222012"]⟩,
  ⟨3,5,(digits "122210202021212"),[digits "200212002122202"]⟩,
  ⟨4,3,(digits "221022100221212"),[digits "0002020001212002"]⟩,
  ⟨6,8,(digits "121212121202002"),[digits "2202121220002"]⟩,
  ⟨5,4,(digits "121202002121212"),[digits "0020202020200121",digits "002020202020020"]⟩,
  ⟨3,6,(digits "202021212121021"),[digits "12120122012201",digits "1212012201221"]⟩,
  ⟨5,8,(digits "212121202002121"),[digits "2220212121",digits "22202121221"]⟩,
  ⟨4,3,(digits "020221020202020"),[digits "122201221200",digits "12220122121"]⟩,
  ⟨1,2,(digits "100221212022212"),[digits "0122212121212"]⟩,
  ⟨2,3,(digits "020202020221002"),[digits "1221200212212"]⟩,
  ⟨4,6,(digits "022210212210221"),[digits "212012201220"]⟩,
  ⟨5,5,(digits "002210221022120"),[digits "12020212002"]⟩]

theorem part1_ok : valid (digits "002210221022120") [digits "12020212002"]
    part1 (Op.bits .turn >>> 67) 57 (digits "202002022102020") [digits "121212020202020"]=true := by
  decide +kernel

def part2 : Route := [
  ⟨4,4,(digits "120021200202122"),[digits "20202122120"]⟩,
  ⟨6,6,(digits "122221212022212"),[digits "120001220"]⟩,
  ⟨2,2,(digits "122120021200202"),[digits "12121221212"]⟩,
  ⟨3,3,(digits "020221002020202"),[digits "122212002122"]⟩,
  ⟨5,6,(digits "202122120021200"),[digits "0202020202"]⟩,
  ⟨4,6,(digits "221022120002210"),[digits "21212212"]⟩,
  ⟨4,3,(digits "200202122120021"),[digits "20212121200",digits "2021212121"]⟩,
  ⟨2,4,(digits "121212121202002"),[digits "2012201220"]⟩,
  ⟨4,5,(digits "020020221020202"),[digits "0122020202"]⟩,
  ⟨4,5,(digits "002121212121202"),[digits "201212002"]⟩,
  ⟨5,4,(digits "221022210212210"),[digits "1212122012"]⟩,
  ⟨2,4,(digits "212102222121212"),[digits "0200202020"]⟩]

theorem part2_ok : valid (digits "212102222121212") [digits "0200202020"]
    part2 (Op.bits .turn >>> 136) 113 (digits "002210221022120") [digits "12020212002"]=true := by
  decide +kernel

def part3 : Route := [
  ⟨4,3,(digits "021212121021202"),[digits "02000021221",digits "020000212220"]⟩,
  ⟨3,3,(digits "121021202000212"),[digits "12201212121200",digits "1220121212121"]⟩,
  ⟨5,5,(digits "202021212121021"),[digits "121222212001",digits "1212222120021"]⟩,
  ⟨5,8,(digits "212121202002121"),[digits "2000202002",digits "200020201"]⟩,
  ⟨3,2,(digits "021202021212121"),[digits "020202122121",digits "020202122202"]⟩]

theorem part3_ok : valid (digits "021202021212121") [digits "020202122121",digits "020202122202"]
    part3 (Op.bits .turn >>> 205) 165 (digits "212102222121212") [digits "0200202020"]=true := by
  decide +kernel

theorem verified : Op.OK .turn .a := by
  refine ⟨part0++(part1++(part2++(part3))),?_,rfl,rfl⟩
  exact join part0_ok (join part1_ok (join part2_ok (part3_ok)))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.TurnA
