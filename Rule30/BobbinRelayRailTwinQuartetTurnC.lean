import Rule30.BobbinRelayRailTwinQuartetGate

/-! Turn on label C. Every listed alternative is checked. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.TurnC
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
  ⟨3,4,(digits "202221212222121"),[digits "201212121220202"]⟩,
  ⟨4,5,(digits "200021212102120"),[digits "212121212020202"]⟩,
  ⟨3,3,(digits "212212002121000"),[digits "0201222121212120"]⟩,
  ⟨4,4,(digits "002022210202121"),[digits "122012201220122000",digits "12201220122012201"]⟩]

theorem part0_ok : valid (digits "002022210202121") [digits "122012201220122000",digits "12201220122012201"]
    part0 (Op.bits .turn >>> 0) 10 pulse [digits "020202122121",digits "020202122202"]=true := by
  decide +kernel

def part1 : Route := [
  ⟨6,7,(digits "212122102212121"),[digits "001212020000000",digits "00121202000001"]⟩,
  ⟨5,3,(digits "202121000202020"),[digits "0002122121220002"]⟩,
  ⟨6,8,(digits "210221022120002"),[digits "20012121212212"]⟩,
  ⟨8,9,(digits "202021212121021"),[digits "1212120202"]⟩,
  ⟨2,4,(digits "221212022212100"),[digits "2021201212"]⟩,
  ⟨4,5,(digits "120021210002122"),[digits "122012212"]⟩,
  ⟨4,4,(digits "100221212022212"),[digits "012212002"]⟩,
  ⟨3,4,(digits "210221022120002"),[digits "212012212"]⟩,
  ⟨4,6,(digits "021200202122120"),[digits "12122202"]⟩,
  ⟨4,4,(digits "002210221022120"),[digits "122201220"]⟩,
  ⟨4,4,(digits "120021200202122"),[digits "200212002"]⟩,
  ⟨4,5,(digits "120002210221022"),[digits "120021222"]⟩]

theorem part1_ok : valid (digits "120002210221022") [digits "120021222"]
    part1 (Op.bits .turn >>> 70) 59 (digits "002022210202121") [digits "122012201220122000",digits "12201220122012201"]=true := by
  decide +kernel

def part2 : Route := [
  ⟨4,4,(digits "122120021200202"),[digits "020201222"]⟩,
  ⟨4,3,(digits "022120002210221"),[digits "122012221200",digits "12201222121"]⟩,
  ⟨2,3,(digits "221020202020020"),[digits "020202020202"]⟩,
  ⟨3,4,(digits "121212212102222"),[digits "1200012200212"]⟩,
  ⟨3,5,(digits "022212122221212"),[digits "120020212212"]⟩,
  ⟨3,3,(digits "100221212022212"),[digits "0122121221200"]⟩,
  ⟨4,5,(digits "122120021210002"),[digits "020020201220"]⟩,
  ⟨3,5,(digits "021200202122120"),[digits "12121212212"]⟩,
  ⟨2,3,(digits "002121212121202"),[digits "22021212121200",digits "2202121212121"]⟩,
  ⟨1,1,(digits "002122120021210"),[digits "0212121212121212"]⟩,
  ⟨2,3,(digits "221022210212210"),[digits "1200212212002122"]⟩,
  ⟨3,4,(digits "202002121212121"),[digits "020012121212121200",digits "02001212121212121"]⟩]

theorem part2_ok : valid (digits "202002121212121") [digits "020012121212121200",digits "02001212121212121"]
    part2 (Op.bits .turn >>> 148) 122 (digits "120002210221022") [digits "120021222"]=true := by
  decide +kernel

def part3 : Route := [
  ⟨2,4,(digits "122221212022212"),[digits "01220122012201220"]⟩,
  ⟨3,3,(digits "212022212100221"),[digits "201220212212120202"]⟩,
  ⟨8,6,(digits "212210221022210"),[digits "20122000020201220"]⟩,
  ⟨4,6,(digits "202020221002020"),[digits "1212120021220212"]⟩,
  ⟨2,2,(digits "021202021212121"),[digits "020012122012121212"]⟩]

theorem part3_ok : valid (digits "021202021212121") [digits "020012122012121212"]
    part3 (Op.bits .turn >>> 206) 165 (digits "202002121212121") [digits "020012121212121200",digits "02001212121212121"]=true := by
  decide +kernel

theorem verified : Op.OK .turn .c := by
  refine ⟨part0++(part1++(part2++(part3))),?_,rfl,rfl⟩
  exact join part0_ok (join part1_ok (join part2_ok (part3_ok)))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.TurnC
