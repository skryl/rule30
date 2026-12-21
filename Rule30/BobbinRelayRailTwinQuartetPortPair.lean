import Rule30.BobbinRelayRailTwinQuartetPort

/-! Pair bridge on every incoming marker. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Port
open RingScan Carry Shadow.Control Counter Growth Stage
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 21000

namespace PairA

def part0 : Route := [
  ⟨8,8,(digits "200212100021221"),[digits "020212002"]⟩,
  ⟨5,6,(digits "002121210212020"),[digits "21212200"]⟩,
  ⟨5,4,(digits "210212020212121"),[digits "021212220"]⟩,
  ⟨8,7,(digits "020202020202210"),[digits "1221200"]⟩,
  ⟨4,5,(digits "210222102122102"),[digits "122120"]⟩,
  ⟨4,3,(digits "210020202020202"),[digits "20201220"]⟩,
  ⟨3,3,(digits "202020200202210"),[digits "0202121212"]⟩,
  ⟨3,4,(digits "122121022221212"),[digits "1200212212"]⟩,
  ⟨3,5,(digits "121222212120222"),[digits "121221200"]⟩,
  ⟨4,3,(digits "210202000221212"),[digits "2122020202"]⟩,
  ⟨5,6,(digits "221212121212210"),[digits "01222220"]⟩,
  ⟨5,5,(digits "020202020212100"),[digits "02020202"]⟩,
  ⟨3,3,(digits "221210221212121"),[digits "200212020"]⟩,
  ⟨4,4,(digits "202121212102120"),[digits "012201212"]⟩]

theorem part0_ok : valid (digits "202121212102120") [digits "012201212"]
    part0 (pair.bits >>> 0) 10 pulse [digits "02020202002"]=true := by
  decide +kernel

theorem verified : pair.Sends 10 (marks .a) 0 [Turn.lead (both .a)] := by
  refine ⟨part0,?_,rfl,rfl⟩
  exact part0_ok

end PairA

namespace PairB

def part0 : Route := [
  ⟨3,4,(digits "121210212020002"),[digits "21202000020201222"]⟩,
  ⟨3,4,(digits "200212100021221"),[digits "02002122220122012"]⟩,
  ⟨2,4,(digits "102122102210222"),[digits "22120021202021221",digits "22120021202021222"]⟩,
  ⟨4,4,(digits "202020202210020"),[digits "12002020200012120"]⟩,
  ⟨6,5,(digits "221200022102210"),[digits "00212201220122000"]⟩,
  ⟨5,5,(digits "022102210221200"),[digits "12002122212122202"]⟩,
  ⟨5,5,(digits "222121002212120"),[digits "2012212121212002"]⟩,
  ⟨3,2,(digits "200022102210221"),[digits "1220122212122012201",digits "1220122212122012202"]⟩,
  ⟨4,4,(digits "221200212002021"),[digits "1221200212212012120"]⟩,
  ⟨2,6,(digits "212020021212121"),[digits "2221200121222020"]⟩,
  ⟨4,3,(digits "210202020200202"),[digits "122212012121202020"]⟩,
  ⟨6,5,(digits "121021212002122"),[digits "121212120200122000"]⟩,
  ⟨5,6,(digits "020212100202020"),[digits "21220122012212002"]⟩,
  ⟨2,3,(digits "022102210202000"),[digits "201221212121212122"]⟩,
  ⟨8,6,(digits "202121212102120"),[digits "012200212"]⟩]

theorem part0_ok : valid (digits "202121212102120") [digits "012200212"]
    part0 (pair.bits >>> 0) 10 pulse [digits "020012122012121212"]=true := by
  decide +kernel

theorem verified : pair.Sends 10 (marks .b) 0 [Turn.lead (both .b)] := by
  refine ⟨part0,?_,rfl,rfl⟩
  exact part0_ok

end PairB

namespace PairC

def part0 : Route := [
  ⟨5,6,(digits "121212020021212"),[digits "2012201220"]⟩,
  ⟨4,5,(digits "202210202020200"),[digits "0122020202"]⟩,
  ⟨5,5,(digits "202020202210020"),[digits "1221212220"]⟩,
  ⟨5,5,(digits "202210020202020"),[digits "0212201220"]⟩,
  ⟨3,3,(digits "022121212122121"),[digits "12020202020"]⟩,
  ⟨6,6,(digits "210222102122102"),[digits "1221202001",digits "12212020020"]⟩,
  ⟨5,3,(digits "200022102210221"),[digits "1220021221200",digits "122002122121"]⟩,
  ⟨1,3,(digits "212121210212020"),[digits "1212212121212"]⟩,
  ⟨4,4,(digits "122121022221212"),[digits "1200212212002"]⟩,
  ⟨3,5,(digits "121222212120222"),[digits "1212212002020"]⟩,
  ⟨5,3,(digits "200221000212121"),[digits "12120122012200"]⟩,
  ⟨3,5,(digits "202121212221020"),[digits "2020000212212"]⟩,
  ⟨7,7,(digits "022102210202000"),[digits "201220121212"]⟩,
  ⟨8,6,(digits "202121212102120"),[digits "012201212"]⟩]

theorem part0_ok : valid (digits "202121212102120") [digits "012201212"]
    part0 (pair.bits >>> 0) 10 pulse [digits "020202122121",digits "020202122202"]=true := by
  decide +kernel

theorem verified : pair.Sends 10 (marks .c) 0 [Turn.lead (both .c)] := by
  refine ⟨part0,?_,rfl,rfl⟩
  exact part0_ok

end PairC

namespace PairD

def part0 : Route := [
  ⟨6,6,(digits "020202210020202"),[digits "1222021221212002"]⟩,
  ⟨5,7,(digits "002021221200212"),[digits "12121212212012"]⟩,
  ⟨3,3,(digits "202020202210020"),[digits "120121212121222"]⟩,
  ⟨4,4,(digits "212020021212121"),[digits "0021221200212212"]⟩,
  ⟨6,5,(digits "020202020202210"),[digits "1220122012122202"]⟩,
  ⟨4,5,(digits "210222102122102"),[digits "121202012221200"]⟩,
  ⟨5,3,(digits "200022102210221"),[digits "12201222201221200"]⟩,
  ⟨4,4,(digits "221200212002021"),[digits "12212002122020202"]⟩,
  ⟨3,6,(digits "202210020202020"),[digits "121212222012212"]⟩,
  ⟨5,4,(digits "021221200212002"),[digits "2020122212121222"]⟩,
  ⟨5,5,(digits "212212121002021"),[digits "1212121212122202"]⟩,
  ⟨3,4,(digits "021221200212121"),[digits "12202021200202020"]⟩,
  ⟨3,4,(digits "022102210202000"),[digits "2012212002020202"]⟩,
  ⟨8,6,(digits "202121212102120"),[digits "012200212"]⟩]

theorem part0_ok : valid (digits "202121212102120") [digits "012200212"]
    part0 (pair.bits >>> 0) 10 pulse [digits "020012202121221212"]=true := by
  decide +kernel

theorem verified : pair.Sends 10 (marks .d) 0 [Turn.lead (both .d)] := by
  refine ⟨part0,?_,rfl,rfl⟩
  exact part0_ok

end PairD

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Port
