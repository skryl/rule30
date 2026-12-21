import Rule30.BobbinRelayRailTwinQuartetPort

/-! Single bridge on every incoming marker. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Port
open RingScan Carry Shadow.Control Counter Growth Stage
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 21000

namespace SingleA

def part0 : Route := [
  ⟨5,8,(digits "121210212020212"),[digits "121212212"]⟩,
  ⟨3,4,(digits "000221212210202"),[digits "212122201",digits "2121222021"]⟩,
  ⟨4,5,(digits "212221020202121"),[digits "121220002",digits "121220021"]⟩,
  ⟨2,2,(digits "200212121021221"),[digits "1212012202",digits "1212012220"]⟩,
  ⟨4,4,(digits "122102222212002"),[digits "01220202020"]⟩,
  ⟨4,4,(digits "221022102212000"),[digits "120012122012"]⟩,
  ⟨4,5,(digits "202022100202020"),[digits "122121221200"]⟩,
  ⟨6,7,(digits "000221022102212"),[digits "1212212002"]⟩,
  ⟨4,4,(digits "212002120020212"),[digits "02020202020"]⟩,
  ⟨4,3,(digits "212000221022102"),[digits "122012202122"]⟩,
  ⟨6,6,(digits "212102120200021"),[digits "12200012200"]⟩,
  ⟨5,6,(digits "120202121212102"),[digits "0200012120"]⟩,
  ⟨3,3,(digits "122102020002212"),[digits "21221200212"]⟩,
  ⟨4,5,(digits "202021212122210"),[digits "2020201222"]⟩,
  ⟨3,4,(digits "200202121002020"),[digits "2122001212"]⟩]

theorem part0_ok : valid (digits "200202121002020") [digits "2122001212"]
    part0 (single.bits >>> 0) 10 pulse [digits "02020202002"]=true := by
  decide +kernel

def part1 : Route := [
  ⟨4,4,(digits "212022212120021"),[digits "1202001212"]⟩,
  ⟨6,5,(digits "202021212121021"),[digits "012201212"]⟩]

theorem part1_ok : valid (digits "202021212121021") [digits "012201212"]
    part1 (single.bits >>> 91) 80 (digits "200202121002020") [digits "2122001212"]=true := by
  decide +kernel

theorem verified : single.Sends 10 (marks .a) 0 [Turn.lead (exceptB .a)] := by
  refine ⟨part0++(part1),?_,rfl,rfl⟩
  exact join part0_ok (part1_ok)

end SingleA

namespace SingleB

def part0 : Route := [
  ⟨3,4,(digits "021221200212100"),[digits "121220212212002122"]⟩,
  ⟨4,7,(digits "100202221020212"),[digits "021221212122020"]⟩,
  ⟨4,5,(digits "121002021212212"),[digits "21212220212212"]⟩,
  ⟨4,3,(digits "100202020020212"),[digits "0122000020202122"]⟩,
  ⟨5,6,(digits "202221212102120"),[digits "202020212122202"]⟩,
  ⟨7,6,(digits "212120200212121"),[digits "02012201220002"]⟩,
  ⟨6,7,(digits "100202020202022"),[digits "1212122020202"]⟩,
  ⟨3,4,(digits "020202002022102"),[digits "1212222012212"]⟩,
  ⟨2,2,(digits "102120200021212"),[digits "122120001220122"]⟩,
  ⟨4,4,(digits "212222121202221"),[digits "021212221212002"]⟩,
  ⟨5,5,(digits "121221210222212"),[digits "120001220021221",digits "1200012200212220"]⟩,
  ⟨6,6,(digits "021221022102221"),[digits "021202002020202"]⟩,
  ⟨3,3,(digits "202221200002020"),[digits "12121200012200212"]⟩,
  ⟨6,7,(digits "210212212002121"),[digits "12202020202000"]⟩,
  ⟨4,4,(digits "222120021221022"),[digits "122120202020202"]⟩]

theorem part0_ok : valid (digits "222120021221022") [digits "122120202020202"]
    part0 (single.bits >>> 0) 10 pulse [digits "020012122012121212"]=true := by
  decide +kernel

def part1 : Route := [
  ⟨7,6,(digits "202021212121021"),[digits "012200212"]⟩]

theorem part1_ok : valid (digits "202021212121021") [digits "012200212"]
    part1 (single.bits >>> 96) 83 (digits "222120021221022") [digits "122120202020202"]=true := by
  decide +kernel

theorem verified : single.Sends 10 (marks .b) 0 [Turn.lead (exceptB .b)] := by
  refine ⟨part0++(part1),?_,rfl,rfl⟩
  exact join part0_ok (part1_ok)

end SingleB

namespace SingleC

def part0 : Route := [
  ⟨5,8,(digits "121210212020212"),[digits "121200"]⟩,
  ⟨5,6,(digits "000202020222120"),[digits "122000",digits "12201"]⟩,
  ⟨3,3,(digits "121212210221212"),[digits "020202"]⟩,
  ⟨3,3,(digits "222102210022121"),[digits "2012212"]⟩,
  ⟨4,4,(digits "202221212102120"),[digits "12122202"]⟩,
  ⟨4,5,(digits "121202221212222"),[digits "0002122"]⟩,
  ⟨3,4,(digits "102212000221022"),[digits "1212212"]⟩,
  ⟨2,4,(digits "210221212121221"),[digits "02020202",digits "0202021"]⟩,
  ⟨3,3,(digits "222121202221212"),[digits "12012201",digits "120122020"]⟩,
  ⟨3,2,(digits "202221210022121"),[digits "020212121200",digits "02021212121"]⟩,
  ⟨3,4,(digits "212000221022102"),[digits "212012121202",digits "21201212121"]⟩,
  ⟨3,4,(digits "221022102221021"),[digits "0121202001",digits "01212020020"]⟩,
  ⟨3,6,(digits "212120200212121"),[digits "200212201",digits "20021221"]⟩,
  ⟨4,3,(digits "022102020202002"),[digits "12200212202",digits "1220021221"]⟩,
  ⟨4,3,(digits "202221200002020"),[digits "1212222021202",digits "121222202121"]⟩]

theorem part0_ok : valid (digits "202221200002020") [digits "1212222021202",digits "121222202121"]
    part0 (single.bits >>> 0) 10 pulse [digits "020202122121",digits "020202122202"]=true := by
  decide +kernel

def part1 : Route := [
  ⟨3,5,(digits "102212121212122"),[digits "01220021221",digits "012200212222"]⟩,
  ⟨3,4,(digits "100221212221022"),[digits "02122212002"]⟩,
  ⟨3,3,(digits "212022212120021"),[digits "120200122020"]⟩,
  ⟨6,5,(digits "202021212121021"),[digits "012201212"]⟩]

theorem part1_ok : valid (digits "202021212121021") [digits "012201212"]
    part1 (single.bits >>> 82) 72 (digits "202221200002020") [digits "1212222021202",digits "121222202121"]=true := by
  decide +kernel

theorem verified : single.Sends 10 (marks .c) 0 [Turn.lead (exceptB .c)] := by
  refine ⟨part0++(part1),?_,rfl,rfl⟩
  exact join part0_ok (part1_ok)

end SingleC

namespace SingleD

def part0 : Route := [
  ⟨1,3,(digits "020202020202210"),[digits "00020200212201220"]⟩,
  ⟨4,7,(digits "210222102122102"),[digits "021212120200212"]⟩,
  ⟨4,5,(digits "222102210212022"),[digits "21212201220122000",digits "2121220122012201",digits "2121220122012202"]⟩,
  ⟨3,3,(digits "020202122120202"),[digits "01212120021212120",digits "01212120021212121"]⟩,
  ⟨3,5,(digits "121221200021212"),[digits "2020202020202020"]⟩,
  ⟨4,3,(digits "221212121221210"),[digits "20201220212122120"]⟩,
  ⟨6,5,(digits "212120200212121"),[digits "02012222012212002"]⟩,
  ⟨5,6,(digits "200212121212120"),[digits "02122012121212212"]⟩,
  ⟨2,4,(digits "222121202221212"),[digits "0121222021212121200",digits "012122202121212121"]⟩,
  ⟨5,4,(digits "221210222212121"),[digits "2121222012201212002"]⟩,
  ⟨3,3,(digits "212222121202221"),[digits "021212212012221212000",digits "021212212012221212002"]⟩,
  ⟨5,5,(digits "121221210222212"),[digits "120000212201212121202",digits "12000021220121212121"]⟩,
  ⟨3,5,(digits "221212222121202"),[digits "12000212220212122121",digits "1200021222021212220"]⟩,
  ⟨5,3,(digits "212002210002121"),[digits "121202001212002020202"]⟩,
  ⟨6,8,(digits "120221022102212"),[digits "2021201220002020202"]⟩]

theorem part0_ok : valid (digits "120221022102212") [digits "2021201220002020202"]
    part0 (single.bits >>> 0) 10 pulse [digits "020012202121221212"]=true := by
  decide +kernel

def part1 : Route := [
  ⟨4,4,(digits "000221022102020"),[digits "20122012201220212212"]⟩,
  ⟨8,6,(digits "202021212121021"),[digits "012201212"]⟩]

theorem part1_ok : valid (digits "202021212121021") [digits "012201212"]
    part1 (single.bits >>> 89) 79 (digits "120221022102212") [digits "2021201220002020202"]=true := by
  decide +kernel

theorem verified : single.Sends 10 (marks .d) 0 [Turn.lead (exceptB .d)] := by
  refine ⟨part0++(part1),?_,rfl,rfl⟩
  exact join part0_ok (part1_ok)

end SingleD

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Port
