import Rule30.BobbinRelayRailTwinQuartetPin

/-! High transfer on label B. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Positive
open RingScan Carry Shadow.Control Counter Growth Stage
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 21000

namespace HighB

def part0 : Route := [
  ⟨3,4,(digits "021221200212100"),[digits "121220212212002122"]⟩,
  ⟨4,7,(digits "100202221020212"),[digits "021221212122020"]⟩,
  ⟨4,5,(digits "121002021212212"),[digits "21212220212212"]⟩,
  ⟨4,3,(digits "100202020020212"),[digits "0122000020202122"]⟩,
  ⟨5,6,(digits "202221212102120"),[digits "202020212122202"]⟩,
  ⟨3,3,(digits "212212002121000"),[digits "12202001212020202",digits "1220200121202021"]⟩,
  ⟨4,6,(digits "221210022121202"),[digits "002122120122201",digits "00212212012221"]⟩,
  ⟨3,2,(digits "000221022102212"),[digits "02122121212121212"]⟩,
  ⟨4,5,(digits "212002120020212"),[digits "2121222021212220"]⟩,
  ⟨6,5,(digits "212222121202221"),[digits "12012221212000202"]⟩,
  ⟨5,5,(digits "121221210222212"),[digits "0202122121212002"]⟩,
  ⟨5,6,(digits "022102020202002"),[digits "01212120021222"]⟩,
  ⟨4,5,(digits "121212120200212"),[digits "20002122012201",digits "20002122012202"]⟩,
  ⟨5,4,(digits "120200212121212"),[digits "01212200012202"]⟩,
  ⟨4,4,(digits "102020202002022"),[digits "21220212122120"]⟩]

theorem part0_ok : valid (digits "102020202002022") [digits "21220212122120"]
    part0 ((front true).bits >>> 0) 10 pulse [digits "020012122012121212"]=true := by
  decide +kernel

def part1 : Route := [
  ⟨2,3,(digits "102020002212122"),[digits "2122021212121200",digits "212202121212121"]⟩,
  ⟨7,8,(digits "221022102212120"),[digits "000121212200"]⟩,
  ⟨4,3,(digits "221022102020000"),[digits "00012200212212"]⟩,
  ⟨4,7,(digits "221002020202020"),[digits "20202020202"]⟩,
  ⟨2,3,(digits "021212121021202"),[digits "202021201212"]⟩,
  ⟨4,5,(digits "022100021212120"),[digits "20002122120"]⟩,
  ⟨6,5,(digits "210221022121202"),[digits "00212212002"]⟩,
  ⟨5,6,(digits "200212210222221"),[digits "02020012120"]⟩,
  ⟨4,4,(digits "200022102210221"),[digits "01220122120"]⟩,
  ⟨5,5,(digits "102210221200022"),[digits "1212202122"]⟩,
  ⟨3,4,(digits "212020021212121"),[digits "0122020202"]⟩,
  ⟨4,4,(digits "022121212122121"),[digits "2001220122"]⟩,
  ⟨4,4,(digits "121210212020212"),[digits "012120002"]⟩,
  ⟨4,4,(digits "121022221212122"),[digits "0212122220",digits "0212122221"]⟩,
  ⟨4,3,(digits "212121210212020"),[digits "020212212002",digits "02021221201"]⟩]

theorem part1_ok : valid (digits "212121210212020") [digits "020212212002",digits "02021221201"]
    part1 ((front true).bits >>> 93) 80 (digits "102020202002022") [digits "21220212122120"]=true := by
  decide +kernel

def part2 : Route := [
  ⟨2,2,(digits "212100202221020"),[digits "12202122121202",digits "122021221212121",digits "122021221212122"]⟩,
  ⟨4,5,(digits "212121002021212"),[digits "12120021221200",digits "1212002122121"]⟩,
  ⟨3,4,(digits "221200212121021"),[digits "1220021220202"]⟩,
  ⟨3,4,(digits "102210202000022"),[digits "2012121212120"]⟩,
  ⟨4,3,(digits "100202020202022"),[digits "12122020212002"]⟩,
  ⟨7,5,(digits "212002121000212"),[digits "002122121221200"]⟩,
  ⟨5,5,(digits "200021212102120"),[digits "120121212020202"]⟩,
  ⟨5,8,(digits "212102120202121"),[digits "121200202020"]⟩,
  ⟨5,6,(digits "120202121212102"),[digits "20202020202"]⟩,
  ⟨3,4,(digits "021212102120200"),[digits "12120122020"]⟩,
  ⟨5,8,(digits "102120202121212"),[digits "2012200"]⟩,
  ⟨4,5,(digits "121212002210002"),[digits "202020"]⟩,
  ⟨4,4,(digits "122102212121212"),[digits "012220"]⟩,
  ⟨5,5,(digits "121000202020202"),[digits "122202"]⟩,
  ⟨4,5,(digits "212121202002121"),[digits "212020"]⟩]

theorem part2_ok : valid (digits "212121202002121") [digits "212020"]
    part2 ((front true).bits >>> 185) 148 (digits "212121210212020") [digits "020212212002",digits "02021221201"]=true := by
  decide +kernel

def part3 : Route := [
  ⟨3,3,(digits "021202021212121"),[digits "12212120",digits "12212121"]⟩,
  ⟨3,4,(digits "000212121021202"),[digits "0012120"]⟩,
  ⟨2,2,(digits "210221022120002"),[digits "021221212"]⟩,
  ⟨4,4,(digits "020221002020202"),[digits "012120200"]⟩,
  ⟨5,5,(digits "202122120021200"),[digits "020212212"]⟩,
  ⟨2,5,(digits "212121202002121"),[digits "20121202",digits "2012121"]⟩,
  ⟨3,2,(digits "021202021212121"),[digits "0202020202"]⟩,
  ⟨3,3,(digits "121221020200022"),[digits "21220121221",digits "212201212220"]⟩,
  ⟨4,5,(digits "102020212121222"),[digits "20202122120"]⟩,
  ⟨4,5,(digits "221002212122210"),[digits "02122020202"]⟩,
  ⟨3,3,(digits "212120222121200"),[digits "120202122012"]⟩,
  ⟨3,2,(digits "210221200022102"),[digits "02021220212212"]⟩,
  ⟨6,6,(digits "002121210212020"),[digits "2122012120002"]⟩,
  ⟨4,4,(digits "120222121222212"),[digits "12122202121212"]⟩,
  ⟨4,4,(digits "020002121210212"),[digits "21212121212202"]⟩]

theorem part3_ok : valid (digits "020002121210212") [digits "21212121212202"]
    part3 ((front true).bits >>> 278) 221 (digits "212121202002121") [digits "212020"]=true := by
  decide +kernel

def part4 : Route := [
  ⟨4,5,(digits "212120222121222"),[digits "20121221212212"]⟩,
  ⟨6,7,(digits "020021212121212"),[digits "201212002020"]⟩,
  ⟨3,2,(digits "212121210212020"),[digits "021212212121212"]⟩,
  ⟨5,6,(digits "212020021212121"),[digits "01222012201212"]⟩,
  ⟨3,3,pulse,[digits "020000212220212"]⟩,
  ⟨5,5,(digits "121212020021212"),[digits "20012201220002"]⟩,
  ⟨5,5,(digits "102122102210222"),[digits "01212121212200"]⟩,
  ⟨4,6,(digits "202020202210020"),[digits "122220122202"]⟩,
  ⟨3,3,(digits "200202210202020"),[digits "12201212020202",digits "1220121202021"]⟩,
  ⟨2,3,(digits "020002121210212"),[digits "21212121212202",digits "2121212121221"]⟩,
  ⟨5,6,(digits "121210212020212"),[digits "002021212120"]⟩,
  ⟨3,4,(digits "212020002121210"),[digits "212122020202",digits "2121220202122"]⟩,
  ⟨4,4,(digits "222212120222121"),[digits "122120122201",digits "1221201222121"]⟩,
  ⟨5,6,(digits "122121022221212"),[digits "02002020202"]⟩,
  ⟨4,3,pulse,[digits "0200002122202"]⟩]

theorem part4_ok : valid pulse [digits "0200002122202"]
    part4 ((front true).bits >>> 361) 278 (digits "020002121210212") [digits "21212121212202"]=true := by
  decide +kernel

def part5 : Route := [
  ⟨5,5,(digits "121212020021212"),[digits "2001220122000"]⟩,
  ⟨4,4,(digits "202210202020200"),[digits "2021212122202"]⟩,
  ⟨4,7,(digits "212121212020021"),[digits "2000202002"]⟩,
  ⟨2,2,(digits "120222121222212"),[digits "1212122012120",digits "1212122012121"]⟩,
  ⟨4,4,(digits "020002121210212"),[digits "21212121212202",digits "2121212121221"]⟩,
  ⟨5,6,(digits "121210212020212"),[digits "002021212120"]⟩,
  ⟨3,4,(digits "212020002121210"),[digits "212122020202",digits "2121220202122"]⟩,
  ⟨4,4,(digits "222212120222121"),[digits "122120122201",digits "1221201222121"]⟩,
  ⟨5,6,(digits "122121022221212"),[digits "02002020202"]⟩,
  ⟨4,3,pulse,[digits "0200002122121",digits "0200002122202"]⟩]

theorem part5_ok : valid pulse [digits "0200002122121",digits "0200002122202"]
    part5 ((front true).bits >>> 452) 346 pulse [digits "0200002122202"]=true := by
  decide +kernel

theorem verified : (front true).Sends 10 (marks .b) (delay (exchange true .b)) (middle (exchange true .b)) := by
  refine ⟨part0++(part1++(part2++(part3++(part4++(part5))))),?_,rfl,rfl⟩
  exact join part0_ok (join part1_ok (join part2_ok (join part3_ok (join part4_ok (part5_ok)))))

end HighB

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Positive
