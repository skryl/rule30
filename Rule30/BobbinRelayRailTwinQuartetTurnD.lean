import Rule30.BobbinRelayRailTwinQuartetGate

/-! Turn on label D. Every listed alternative is checked. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.TurnD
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
  ⟨3,3,(digits "102221021221022"),[digits "12121212121212220"]⟩,
  ⟨5,5,(digits "120021221210212"),[digits "21202020202001212"]⟩,
  ⟨4,4,(digits "002121210212212"),[digits "00021222020200202"]⟩]

theorem part0_ok : valid (digits "002121210212212") [digits "00021222020200202"]
    part0 (Op.bits .turn >>> 0) 10 pulse [digits "020012202121221212"]=true := by
  decide +kernel

def part1 : Route := [
  ⟨4,4,(digits "221022222120021"),[digits "221212201212020202"]⟩,
  ⟨5,6,(digits "122120021210002"),[digits "12221212122012201",digits "122212121220122021"]⟩,
  ⟨3,4,(digits "020221002020202"),[digits "012120200002122202",digits "01212020000212221"]⟩,
  ⟨5,8,(digits "202122120021200"),[digits "02122121212120"]⟩,
  ⟨2,5,(digits "212121202002121"),[digits "2120021221212"]⟩,
  ⟨3,2,(digits "021202021212121"),[digits "020021200212212"]⟩,
  ⟨3,4,(digits "000212121021202"),[digits "212122002122020"]⟩,
  ⟨3,4,(digits "122120021210002"),[digits "0202020212121200",digits "020202021212121"]⟩,
  ⟨1,3,(digits "020020221020202"),[digits "012120202020202"]⟩,
  ⟨3,4,(digits "102222121212212"),[digits "020020202021220"]⟩,
  ⟨3,3,(digits "221212022212122"),[digits "1220121221212212"]⟩,
  ⟨4,5,(digits "021202000212121"),[digits "2121220021201212"]⟩]

theorem part1_ok : valid (digits "021202000212121") [digits "2121220021201212"]
    part1 (Op.bits .turn >>> 81) 67 (digits "002121210212212") [digits "00021222020200202"]=true := by
  decide +kernel

def part2 : Route := [
  ⟨4,4,(digits "122221212022212"),[digits "1201212121212120"]⟩,
  ⟨7,5,(digits "020221002020202"),[digits "1222020012120202"]⟩,
  ⟨4,5,(digits "212210221022210"),[digits "012120200121220"]⟩,
  ⟨4,6,(digits "202020221002020"),[digits "1222021212212"]⟩,
  ⟨2,2,(digits "021202021212121"),[digits "020201220121202",digits "02020122012121"]⟩,
  ⟨3,4,(digits "000212121021202"),[digits "212120202020202"]⟩,
  ⟨3,4,(digits "122120021210002"),[digits "020212222012212"]⟩,
  ⟨3,5,(digits "021200202122120"),[digits "020012122012201",digits "020012122012202"]⟩,
  ⟨4,4,(digits "002210221022120"),[digits "1202001220202020"]⟩,
  ⟨3,3,(digits "221022210212210"),[digits "12121212120001220"]⟩,
  ⟨4,5,(digits "221002020202020"),[digits "0212020202020202"]⟩,
  ⟨5,4,(digits "122120021200202"),[digits "12121202012201220"]⟩]

theorem part2_ok : valid (digits "122120021200202") [digits "12121202012201220"]
    part2 (Op.bits .turn >>> 144) 119 (digits "021202000212121") [digits "2121220021201212"]=true := by
  decide +kernel

def part3 : Route := [
  ⟨4,4,(digits "022120002210221"),[digits "21202020212121222"]⟩,
  ⟨4,5,(digits "202122120021200"),[digits "0202121212000202"]⟩,
  ⟨7,7,(digits "021202021212121"),[digits "02020202002"]⟩]

theorem part3_ok : valid (digits "021202021212121") [digits "02020202002"]
    part3 (Op.bits .turn >>> 214) 170 (digits "122120021200202") [digits "12121202012201220"]=true := by
  decide +kernel

theorem verified : Op.OK .turn .d := by
  refine ⟨part0++(part1++(part2++(part3))),?_,rfl,rfl⟩
  exact join part0_ok (join part1_ok (join part2_ok (part3_ok)))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.TurnD
