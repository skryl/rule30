import Rule30.BobbinRelayRailTwinQuartetGate

/-! Merge on label A. Every listed alternative is checked. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.MergeA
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
  ⟨2,2,(digits "212102120202121"),[digits "0212122121212120",digits "0212122121212121"]⟩]

theorem part0_ok : valid (digits "212102120202121") [digits "0212122121212120",digits "0212122121212121"]
    part0 (Op.bits .merge >>> 0) 10 pulse [digits "02020202002"]=true := by
  decide +kernel

def part1 : Route := [
  ⟨4,5,(digits "221212222121202"),[digits "201222121220002",digits "20122212122001"]⟩,
  ⟨5,5,(digits "222121202221212"),[digits "00212020202020"]⟩,
  ⟨4,4,(digits "020002212122102"),[digits "12121222212001",digits "12121222212002"]⟩,
  ⟨4,7,(digits "212122210202021"),[digits "12020012120"]⟩,
  ⟨3,3,(digits "121002020200202"),[digits "1220122212120",digits "1220122212121"]⟩,
  ⟨5,5,(digits "202022212121021"),[digits "000122002120"]⟩,
  ⟨4,4,(digits "221212022212122"),[digits "121220122120"]⟩,
  ⟨2,6,(digits "202020221002020"),[digits "2021221212"]⟩,
  ⟨5,5,(digits "221002020202020"),[digits "121212000"]⟩,
  ⟨4,3,(digits "210221022210212"),[digits "02120202020"]⟩,
  ⟨3,5,(digits "121202002121212"),[digits "2002120202"]⟩,
  ⟨6,7,(digits "202122120021200"),[digits "12122202"]⟩]

theorem part1_ok : valid (digits "202122120021200") [digits "12122202"]
    part1 (Op.bits .merge >>> 66) 56 (digits "212102120202121") [digits "0212122121212120",digits "0212122121212121"]=true := by
  decide +kernel

def part2 : Route := [
  ⟨4,4,(digits "221022120002210"),[digits "122201220"]⟩,
  ⟨4,4,(digits "200202122120021"),[digits "200212002"]⟩,
  ⟨4,5,(digits "210221022120002"),[digits "120021222"]⟩,
  ⟨4,4,(digits "021200202122120"),[digits "020201222"]⟩,
  ⟨4,3,(digits "002210221022120"),[digits "122012221200",digits "12201222121"]⟩,
  ⟨2,3,(digits "202020020221020"),[digits "020202020202"]⟩,
  ⟨3,4,(digits "212102222121212"),[digits "1200012200212"]⟩,
  ⟨3,5,(digits "122221212022212"),[digits "120020212212"]⟩,
  ⟨3,3,(digits "212022212100221"),[digits "0122121221200"]⟩,
  ⟨4,5,(digits "021210002122120"),[digits "020020201220"]⟩,
  ⟨3,5,(digits "202122120021200"),[digits "12121212212"]⟩,
  ⟨2,3,(digits "212121202002121"),[digits "22021212121200",digits "2202121212121"]⟩]

theorem part2_ok : valid (digits "212121202002121") [digits "22021212121200",digits "2202121212121"]
    part2 (Op.bits .merge >>> 139) 115 (digits "202122120021200") [digits "12122202"]=true := by
  decide +kernel

def part3 : Route := [
  ⟨1,1,(digits "120021210002122"),[digits "0212121212121212"]⟩,
  ⟨2,3,(digits "210212210221022"),[digits "1200212212002122"]⟩,
  ⟨3,4,(digits "121212121202002"),[digits "020012121212121200",digits "02001212121212121"]⟩,
  ⟨2,4,(digits "212022212122221"),[digits "01220122012201220"]⟩,
  ⟨3,3,(digits "212100221212022"),[digits "201220212212120202"]⟩,
  ⟨8,6,(digits "221022210212210"),[digits "20122000020201220"]⟩,
  ⟨4,6,(digits "221002020202020"),[digits "1212120021220212"]⟩,
  ⟨2,2,(digits "021212121021202"),[digits "020012122012121212"]⟩]

theorem part3_ok : valid (digits "021212121021202") [digits "020012122012121212"]
    part3 (Op.bits .merge >>> 203) 163 (digits "212121202002121") [digits "22021212121200",digits "2202121212121"]=true := by
  decide +kernel

theorem verified : Op.OK .merge .a := by
  refine ⟨part0++(part1++(part2++(part3))),?_,rfl,rfl⟩
  exact join part0_ok (join part1_ok (join part2_ok (part3_ok)))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.MergeA
