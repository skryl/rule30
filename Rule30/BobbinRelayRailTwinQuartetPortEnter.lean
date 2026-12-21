import Rule30.BobbinRelayRailTwinQuartetPort

/-! Enter bridge on every incoming marker. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Port
open RingScan Carry Shadow.Control Counter Growth Stage
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 21000

namespace EnterLow

def part0 : Route := [
  ⟨2,2,(digits "022102210221200"),[digits "0122012120",digits "0122012121"]⟩,
  ⟨2,2,(digits "212122121022121"),[digits "1221212121200",digits "122121212121"]⟩,
  ⟨2,3,(digits "200212100021221"),[digits "2121222021212"]⟩,
  ⟨1,3,(digits "121022121212122"),[digits "0020212121212"]⟩,
  ⟨2,2,(digits "100021221200212"),[digits "12221200212212"]⟩,
  ⟨3,3,(digits "221200212002021"),[digits "2021212122012201",digits "2021212122012202"]⟩,
  ⟨2,4,(digits "212020021212121"),[digits "2012201212212121",digits "2012201212212122"]⟩,
  ⟨2,3,(digits "121222212120222"),[digits "2012122201220121",digits "20121222012201220"]⟩,
  ⟨3,4,(digits "212120222121002"),[digits "01222020122021202",digits "0122202012202121"]⟩,
  ⟨4,4,(digits "200212100021221"),[digits "02012201222012202",digits "0201220122201221"]⟩,
  ⟨4,5,(digits "002212120222121"),[digits "01220122222021202",digits "0122012222202121"]⟩,
  ⟨4,4,(digits "221200212100021"),[digits "12200212212020000",digits "1220021221202001"]⟩,
  ⟨3,3,(digits "212002021221200"),[digits "12121202012212002"]⟩,
  ⟨4,4,(digits "022102210221200"),[digits "21202020212020200"]⟩,
  ⟨4,5,(digits "200212002021221"),[digits "0202121212122120"]⟩]

theorem part0_ok : valid (digits "200212002021221") [digits "0202121212122120"]
    part0 (enter.bits >>> 0) 0 pulse [digits "012200212"]=true := by
  decide +kernel

def part1 : Route := [
  ⟨7,7,(digits "212121210212020"),[digits "02020202002"]⟩]

theorem part1_ok : valid (digits "212121210212020") [digits "02020202002"]
    part1 (enter.bits >>> 72) 51 (digits "200212002021221") [digits "0202121212122120"]=true := by
  decide +kernel

theorem verified : enter.Sends 0 [Turn.lead false] 10 (marks (first false)) := by
  refine ⟨part0++(part1),?_,rfl,rfl⟩
  exact join part0_ok (part1_ok)

end EnterLow

namespace EnterHigh

def part0 : Route := [
  ⟨2,2,(digits "022102210221200"),[digits "0122002122"]⟩,
  ⟨2,2,(digits "212122121022121"),[digits "12212120202"]⟩,
  ⟨5,6,(digits "121022121212122"),[digits "0020212212"]⟩,
  ⟨4,3,(digits "212121210212020"),[digits "020202120202"]⟩,
  ⟨5,6,(digits "212020021212121"),[digits "20122012200"]⟩,
  ⟨4,5,(digits "210202020200202"),[digits "0122020202"]⟩,
  ⟨4,5,(digits "121212020021212"),[digits "201212002"]⟩,
  ⟨5,4,(digits "102122102210222"),[digits "1212122012"]⟩,
  ⟨2,4,(digits "221212122121022"),[digits "0200202020"]⟩,
  ⟨4,3,(digits "210212020212121"),[digits "02000021221",digits "020000212220"]⟩,
  ⟨3,3,(digits "020002121210212"),[digits "12201212121200",digits "1220121212121"]⟩,
  ⟨5,5,(digits "121210212020212"),[digits "121222212001",digits "1212222120021"]⟩,
  ⟨5,8,(digits "020021212121212"),[digits "2000202002",digits "200020201"]⟩,
  ⟨3,2,(digits "212121210212020"),[digits "020202122121",digits "020202122202"]⟩]

theorem part0_ok : valid (digits "212121210212020") [digits "020202122121",digits "020202122202"]
    part0 (enter.bits >>> 0) 0 pulse [digits "012201212"]=true := by
  decide +kernel

theorem verified : enter.Sends 0 [Turn.lead true] 10 (marks (first true)) := by
  refine ⟨part0,?_,rfl,rfl⟩
  exact part0_ok

end EnterHigh

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Port
