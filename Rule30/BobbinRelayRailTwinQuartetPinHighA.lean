import Rule30.BobbinRelayRailTwinQuartetPin

/-! High transfer on label A. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Positive
open RingScan Carry Shadow.Control Counter Growth Stage
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 21000

namespace HighA

def part0 : Route := [
  ⟨5,8,(digits "121210212020212"),[digits "121212212"]⟩,
  ⟨3,4,(digits "000221212210202"),[digits "212122201",digits "2121222021"]⟩,
  ⟨4,5,(digits "212221020202121"),[digits "121220002",digits "121220021"]⟩,
  ⟨2,2,(digits "200212121021221"),[digits "1212012202",digits "1212012220"]⟩,
  ⟨4,4,(digits "122102222212002"),[digits "01220202020"]⟩,
  ⟨3,3,(digits "202020202022100"),[digits "122002120202"]⟩,
  ⟨4,5,(digits "102221021221022"),[digits "121212020202"]⟩,
  ⟨5,3,(digits "000221022102212"),[digits "12201220122000"]⟩,
  ⟨5,5,(digits "202221210022121"),[digits "1202001220002"]⟩,
  ⟨3,6,(digits "212000221022102"),[digits "20202020201",digits "202020202021"]⟩,
  ⟨4,3,(digits "212212002120020"),[digits "2020122021201",digits "2020122021202"]⟩,
  ⟨4,5,(digits "102212000221022"),[digits "212012221200"]⟩,
  ⟨3,5,(digits "021221022102221"),[digits "22120121212"]⟩,
  ⟨4,4,(digits "020202022100202"),[digits "12002122120"]⟩,
  ⟨6,5,(digits "212000221022102"),[digits "00212212002"]⟩]

theorem part0_ok : valid (digits "212000221022102") [digits "00212212002"]
    part0 ((front true).bits >>> 0) 10 pulse [digits "02020202002"]=true := by
  decide +kernel

def part1 : Route := [
  ⟨5,5,(digits "202121002022210"),[digits "1212222220"]⟩,
  ⟨5,5,(digits "021212122210202"),[digits "0202122212"]⟩,
  ⟨4,4,(digits "221212221022100"),[digits "121202001212"]⟩,
  ⟨3,4,(digits "022212120021212"),[digits "20200212122"]⟩,
  ⟨2,4,(digits "221002020202020"),[digits "12202121212"]⟩,
  ⟨4,4,(digits "210221022210212"),[digits "00020201222"]⟩,
  ⟨5,5,(digits "102121200212212"),[digits "120200202020"]⟩,
  ⟨3,5,(digits "210221022121202"),[digits "12120001220"]⟩,
  ⟨4,4,(digits "210221020200002"),[digits "1212120200"]⟩,
  ⟨4,5,(digits "210020202020202"),[digits "021212212"]⟩,
  ⟨5,4,(digits "202020202210020"),[digits "12120121212"]⟩,
  ⟨4,4,(digits "212020021212121"),[digits "01220200202"]⟩,
  ⟨4,3,(digits "022121212122121"),[digits "1222020202020"]⟩,
  ⟨2,3,(digits "021221200212100"),[digits "2122020212012"]⟩,
  ⟨3,4,(digits "200212002021221"),[digits "1221212121222"]⟩]

theorem part1_ok : valid (digits "200212002021221") [digits "1221212121222"]
    part1 ((front true).bits >>> 89) 77 (digits "212000221022102") [digits "00212212002"]=true := by
  decide +kernel

def part2 : Route := [
  ⟨4,7,(digits "200022102210221"),[digits "20020202020"]⟩,
  ⟨3,2,(digits "102210222102122"),[digits "0212201212212"]⟩,
  ⟨7,7,(digits "121212221020202"),[digits "20200002020"]⟩,
  ⟨3,4,(digits "212100202020020"),[digits "212212121212"]⟩,
  ⟨3,3,(digits "002122102222212"),[digits "1221200212212"]⟩,
  ⟨5,4,(digits "000212212002121"),[digits "20121212202122"]⟩,
  ⟨3,3,(digits "020202022100202"),[digits "002020122020202"]⟩,
  ⟨7,6,(digits "200021212102120"),[digits "12012120200000"]⟩,
  ⟨4,7,(digits "121202221212222"),[digits "121221200212"]⟩,
  ⟨5,6,(digits "221212222121202"),[digits "0212120202"]⟩,
  ⟨4,5,(digits "021212102120200"),[digits "121200202"]⟩,
  ⟨4,7,(digits "202221212222121"),[digits "0212212"]⟩,
  ⟨3,4,(digits "022210202121002"),[digits "2121221",digits "21212220"]⟩,
  ⟨4,5,(digits "020212122121210"),[digits "2122120"]⟩,
  ⟨5,4,(digits "022100221212221"),[digits "2121220"]⟩]

theorem part2_ok : valid (digits "022100221212221") [digits "2121220"]
    part2 ((front true).bits >>> 176) 140 (digits "200212002021221") [digits "1221212121222"]=true := by
  decide +kernel

def part3 : Route := [
  ⟨3,4,(digits "021212022212120"),[digits "1212212"]⟩,
  ⟨2,3,(digits "202020221002020"),[digits "1212121200",digits "121212121"]⟩,
  ⟨4,5,(digits "210212210221022"),[digits "020020202"]⟩,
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
    part3 ((front true).bits >>> 270) 214 (digits "022100221212221") [digits "2121220"]=true := by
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
    part4 ((front true).bits >>> 351) 273 (digits "212121212020021") [digits "12121200121",digits "1212120020"]=true := by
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
    part5 ((front true).bits >>> 438) 339 (digits "100021221200212") [digits "0200212221",digits "02002122220"]=true := by
  decide +kernel

theorem verified : (front true).Sends 10 (marks .a) (delay (exchange true .a)) (middle (exchange true .a)) := by
  refine ⟨part0++(part1++(part2++(part3++(part4++(part5))))),?_,rfl,rfl⟩
  exact join part0_ok (join part1_ok (join part2_ok (join part3_ok (join part4_ok (part5_ok)))))

end HighA

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Positive
