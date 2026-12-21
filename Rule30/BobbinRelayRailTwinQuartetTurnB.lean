import Rule30.BobbinRelayRailTwinQuartetGate

/-! Turn on label B. Every listed alternative is checked. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.TurnB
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
  ⟨3,3,(digits "202020202022100"),[digits "122121221202002"]⟩,
  ⟨4,4,(digits "102221021221022"),[digits "121212200122021202",digits "12121220012202121"]⟩]

theorem part0_ok : valid (digits "102221021221022") [digits "121212200122021202",digits "12121220012202121"]
    part0 (Op.bits .turn >>> 0) 10 pulse [digits "020012122012121212"]=true := by
  decide +kernel

def part1 : Route := [
  ⟨5,5,(digits "120021221210212"),[digits "212020012121220202"]⟩,
  ⟨4,4,(digits "002121210212212"),[digits "000212202021212212"]⟩,
  ⟨3,3,(digits "102020000221022"),[digits "0012121212121221200"]⟩,
  ⟨4,6,(digits "020202020221002"),[digits "120121212122012201",digits "120121212122012202"]⟩,
  ⟨4,4,(digits "121202002121212"),[digits "002020202121220121",digits "0020202021212201220"]⟩,
  ⟨3,6,(digits "202021212121021"),[digits "1212012121212220",digits "1212012121212222"]⟩,
  ⟨4,5,(digits "121212212102222"),[digits "120001220021221",digits "1200012200212220"]⟩,
  ⟨6,6,(digits "210212210221022"),[digits "021202002020202"]⟩,
  ⟨3,5,(digits "121212121202002"),[digits "20021220121221",digits "200212201212220"]⟩,
  ⟨5,6,(digits "022210212210221"),[digits "22121212012201",digits "22121212012220"]⟩,
  ⟨2,3,(digits "102222121212212"),[digits "002122121212120",digits "002122121212121"]⟩,
  ⟨2,2,(digits "002122120021210"),[digits "021212121212121200",digits "02121212121212121"]⟩]

theorem part1_ok : valid (digits "002122120021210") [digits "021212121212121200",digits "02121212121212121"]
    part1 (Op.bits .turn >>> 68) 58 (digits "102221021221022") [digits "121212200122021202",digits "12121220012202121"]=true := by
  decide +kernel

def part2 : Route := [
  ⟨3,4,(digits "120021200202122"),[digits "20012120200121200",digits "20012120200121202"]⟩,
  ⟨2,3,(digits "202002121212121"),[digits "020012121212121212"]⟩,
  ⟨3,5,(digits "021212121021202"),[digits "21200212212002122"]⟩,
  ⟨5,3,(digits "121202002121212"),[digits "1212120202122120200"]⟩,
  ⟨5,5,(digits "212210221022210"),[digits "2012200002020122002",digits "201220000202012201"]⟩,
  ⟨4,6,(digits "202020221002020"),[digits "121212002122021202",digits "12121200212202121"]⟩,
  ⟨3,3,(digits "020221020202020"),[digits "1222121200202020202"]⟩,
  ⟨2,3,(digits "000212121021202"),[digits "2120200002020122212"]⟩,
  ⟨6,7,(digits "020020221020202"),[digits "00122012221212200"]⟩,
  ⟨5,5,(digits "002020202020221"),[digits "12002020200012120"]⟩,
  ⟨4,4,(digits "221022210212210"),[digits "120122201220200212"]⟩,
  ⟨3,4,(digits "202002121212121"),[digits "020202020020212212"]⟩]

theorem part2_ok : valid (digits "202002121212121") [digits "020202020020212212"]
    part2 (Op.bits .turn >>> 137) 113 (digits "002122120021210") [digits "021212121212121200",digits "02121212121212121"]=true := by
  decide +kernel

def part3 : Route := [
  ⟨4,5,(digits "020202020020221"),[digits "121221200202020202"]⟩,
  ⟨3,3,(digits "212212102222121"),[digits "21212201220200202020"]⟩,
  ⟨4,4,(digits "202021212121021"),[digits "12121212121212020202"]⟩,
  ⟨3,3,(digits "212121021202000"),[digits "122000202012222012212"]⟩,
  ⟨5,6,(digits "021202021212121"),[digits "020012202121221212"]⟩]

theorem part3_ok : valid (digits "021202021212121") [digits "020012202121221212"]
    part3 (Op.bits .turn >>> 206) 165 (digits "202002121212121") [digits "020202020020212212"]=true := by
  decide +kernel

theorem verified : Op.OK .turn .b := by
  refine ⟨part0++(part1++(part2++(part3))),?_,rfl,rfl⟩
  exact join part0_ok (join part1_ok (join part2_ok (part3_ok)))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.TurnB
