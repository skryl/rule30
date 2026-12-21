import Rule30.BobbinRelayRailTwinQuartetPin

/-! Low transfer on label B. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Positive
open RingScan Carry Shadow.Control Counter Growth Stage
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 21000

namespace LowB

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
    part0 ((front false).bits >>> 0) 10 pulse [digits "020012122012121212"]=true := by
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
    part1 ((front false).bits >>> 93) 80 (digits "102020202002022") [digits "21220212122120"]=true := by
  decide +kernel

def part2 : Route := [
  ⟨2,2,(digits "212100202221020"),[digits "12202122121202",digits "122021221212121",digits "122021221212122"]⟩,
  ⟨4,5,(digits "212121002021212"),[digits "12120021221200",digits "1212002122121"]⟩,
  ⟨3,4,(digits "221200212121021"),[digits "1220021220202"]⟩,
  ⟨3,4,(digits "102210202000022"),[digits "2012121212120"]⟩,
  ⟨4,3,(digits "100202020202022"),[digits "12122020212002"]⟩,
  ⟨6,5,(digits "022102212000221"),[digits "01220122201220"]⟩,
  ⟨5,4,(digits "212000221022102"),[digits "12212002122222"]⟩,
  ⟨5,6,(digits "121202221210022"),[digits "1200212122202"]⟩,
  ⟨3,6,(digits "102212000221022"),[digits "12221201220"]⟩,
  ⟨3,4,(digits "021221022102221"),[digits "12122001220"]⟩,
  ⟨2,4,(digits "212121221210222"),[digits "12121221212"]⟩,
  ⟨4,7,(digits "102120202121212"),[digits "20200202"]⟩,
  ⟨4,5,(digits "121212002210002"),[digits "2012120"]⟩,
  ⟨2,3,(digits "020212122121210"),[digits "21221212"]⟩,
  ⟨4,3,(digits "020200202121002"),[digits "012120200"]⟩]

theorem part2_ok : valid (digits "020200202121002") [digits "012120200"]
    part2 ((front false).bits >>> 185) 148 (digits "212121210212020") [digits "020212212002",digits "02021221201"]=true := by
  decide +kernel

def part3 : Route := [
  ⟨4,5,(digits "021212022212120"),[digits "12122120"]⟩,
  ⟨4,4,(digits "120021210002122"),[digits "1220122000",digits "122012201"]⟩,
  ⟨2,4,(digits "210212210221022"),[digits "020020202"]⟩,
  ⟨3,3,(digits "121212121202002"),[digits "1212121200"]⟩,
  ⟨5,5,(digits "121202002121212"),[digits "0122002122"]⟩,
  ⟨3,2,(digits "202021212121021"),[digits "120021220212"]⟩,
  ⟨4,5,(digits "121212212102222"),[digits "12200002020"]⟩,
  ⟨4,7,(digits "021202021212121"),[digits "12122120"]⟩,
  ⟨3,4,(digits "121221020200022"),[digits "21200212"]⟩,
  ⟨3,4,(digits "202121221212100"),[digits "12201220"]⟩,
  ⟨3,3,(digits "212102122120021"),[digits "12122012"]⟩,
  ⟨3,3,(digits "200002210221020"),[digits "002122202"]⟩,
  ⟨4,4,(digits "020202210020202"),[digits "1220122002",digits "122012201"]⟩,
  ⟨4,5,(digits "102122102210222"),[digits "121202002",digits "12120201"]⟩,
  ⟨3,2,(digits "212121212020021"),[digits "12121200121",digits "1212120020"]⟩]

theorem part3_ok : valid (digits "212121212020021") [digits "12121200121",digits "1212120020"]
    part3 ((front false).bits >>> 269) 213 (digits "020200202121002") [digits "012120200"]=true := by
  decide +kernel

def part4 : Route := [
  ⟨4,4,(digits "200202210202020"),[digits "0202020202"]⟩,
  ⟨5,7,(digits "020202020202210"),[digits "12121222"]⟩,
  ⟨5,4,(digits "200212002021221"),[digits "202012220",digits "202012221"]⟩,
  ⟨5,6,(digits "100021221200212"),[digits "02002020"]⟩,
  ⟨3,5,(digits "221200212002021"),[digits "12121200",digits "1212121"]⟩,
  ⟨2,3,(digits "212020021212121"),[digits "22021212"]⟩,
  ⟨3,2,pulse,[digits "0202020202"]⟩,
  ⟨3,5,(digits "121210212020002"),[digits "222012212"]⟩,
  ⟨2,3,(digits "210221200022102"),[digits "121212121200",digits "12121212121"]⟩,
  ⟨3,4,(digits "102122102210222"),[digits "12121220202"]⟩,
  ⟨4,3,(digits "202020202210020"),[digits "2020201220212"]⟩,
  ⟨4,4,(digits "222102122102210"),[digits "2012200002020"]⟩,
  ⟨5,7,(digits "022102210221200"),[digits "20202001212"]⟩,
  ⟨6,5,(digits "212020002121210"),[digits "2120200002"]⟩,
  ⟨3,4,(digits "100021221200212"),[digits "0200212221",digits "02002122220"]⟩]

theorem part4_ok : valid (digits "100021221200212") [digits "0200212221",digits "02002122220"]
    part4 ((front false).bits >>> 351) 273 (digits "212121212020021") [digits "12121200121",digits "1212120020"]=true := by
  decide +kernel

def part5 : Route := [
  ⟨5,6,(digits "210212020002121"),[digits "20121221202",digits "2012122121"]⟩,
  ⟨2,3,(digits "221200022102210"),[digits "12220122000",digits "1222012201"]⟩,
  ⟨2,2,(digits "210202020200202"),[digits "122020020202"]⟩,
  ⟨4,5,(digits "121212020021212"),[digits "02020202002"]⟩,
  ⟨4,5,(digits "202210202020200"),[digits "1212212002"]⟩,
  ⟨3,3,(digits "221212122121022"),[digits "212122012201",digits "2121220122020"]⟩,
  ⟨3,3,(digits "120222121222212"),[digits "0212121212121",digits "02121212121222"]⟩,
  ⟨3,3,(digits "121002212120222"),[digits "12020012120200"]⟩,
  ⟨5,7,(digits "212120222121222"),[digits "120020212212"]⟩,
  ⟨3,3,(digits "222121002212120"),[digits "0122121221200"]⟩,
  ⟨4,5,(digits "100021221200212"),[digits "020020201220"]⟩,
  ⟨3,5,(digits "221200212002021"),[digits "12121212212"]⟩,
  ⟨2,3,(digits "212020021212121"),[digits "22021212121200",digits "2202121212121"]⟩,
  ⟨0,1,(digits "221200022102210"),[digits "122121212121212"]⟩,
  ⟨1,1,pulse,[digits "0202020202020202000",digits "0202020202020202001",digits "020202020202020201",digits "020202020202020202",digits "02020202020202021"]⟩]

theorem part5_ok : valid pulse [digits "0202020202020202000",digits "0202020202020202001",digits "020202020202020201",digits "020202020202020202",digits "02020202020202021"]
    part5 ((front false).bits >>> 438) 339 (digits "100021221200212") [digits "0200212221",digits "02002122220"]=true := by
  decide +kernel

theorem verified : (front false).Sends 10 (marks .b) (delay (exchange false .b)) (middle (exchange false .b)) := by
  refine ⟨part0++(part1++(part2++(part3++(part4++(part5))))),?_,rfl,rfl⟩
  exact join part0_ok (join part1_ok (join part2_ok (join part3_ok (join part4_ok (part5_ok)))))

end LowB

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Positive
