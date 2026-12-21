import Rule30.BobbinRelayRailTwinQuartetPin

/-! Low transfer on label A. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Positive
open RingScan Carry Shadow.Control Counter Growth Stage
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 21000

namespace LowA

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
    part0 ((front false).bits >>> 0) 10 pulse [digits "02020202002"]=true := by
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
    part1 ((front false).bits >>> 89) 77 (digits "212000221022102") [digits "00212212002"]=true := by
  decide +kernel

def part2 : Route := [
  ⟨4,7,(digits "200022102210221"),[digits "20020202020"]⟩,
  ⟨3,2,(digits "102210222102122"),[digits "0212201212212"]⟩,
  ⟨7,7,(digits "121212221020202"),[digits "20200002020"]⟩,
  ⟨3,4,(digits "212100202020020"),[digits "212212121212"]⟩,
  ⟨3,3,(digits "002122102222212"),[digits "1221200212212"]⟩,
  ⟨5,4,(digits "000212212002121"),[digits "20121212202122"]⟩,
  ⟨3,3,(digits "020202022100202"),[digits "002020122020202"]⟩,
  ⟨6,5,(digits "212000221022102"),[digits "122120012120122"]⟩,
  ⟨3,4,(digits "221022102221021"),[digits "120202001220122"]⟩,
  ⟨4,8,(digits "202022100202020"),[digits "200020212212"]⟩,
  ⟨6,6,(digits "022121202221210"),[digits "12002122120"]⟩,
  ⟨5,8,(digits "202221212222121"),[digits "02002020"]⟩,
  ⟨5,6,(digits "121212002210002"),[digits "212002"]⟩,
  ⟨6,5,(digits "212120221022102"),[digits "0020202"]⟩,
  ⟨4,6,(digits "020000221022102"),[digits "12002"]⟩]

theorem part2_ok : valid (digits "020000221022102") [digits "12002"]
    part2 ((front false).bits >>> 176) 140 (digits "200212002021221") [digits "1221212121222"]=true := by
  decide +kernel

def part3 : Route := [
  ⟨2,2,(digits "121212212102212"),[digits "20201220",digits "20201222"]⟩,
  ⟨3,4,(digits "022212122221212"),[digits "20122002",digits "2012201"]⟩,
  ⟨6,5,(digits "121212121202002"),[digits "1202002"]⟩,
  ⟨3,4,(digits "121021202021212"),[digits "02021221",digits "02021222"]⟩,
  ⟨3,2,(digits "021210002122120"),[digits "0122001212"]⟩,
  ⟨3,4,(digits "202122120021200"),[digits "0202020122"]⟩,
  ⟨4,6,(digits "221022120002210"),[digits "21212122"]⟩,
  ⟨4,3,(digits "200202122120021"),[digits "202121221",digits "2021212220"]⟩,
  ⟨5,5,(digits "202121221212100"),[digits "1212122000",digits "121212201"]⟩,
  ⟨3,4,(digits "212102122120021"),[digits "1220212212"]⟩,
  ⟨4,4,(digits "222221200212210"),[digits "1221212202"]⟩,
  ⟨4,3,(digits "210221200022102"),[digits "020212202122"]⟩,
  ⟨5,5,(digits "002212120222121"),[digits "1220202122001",digits "12202021220021",digits "122020212201"]⟩,
  ⟨4,4,(digits "221200212100021"),[digits "12120021221200",digits "1212002122121"]⟩,
  ⟨2,2,(digits "222102122102210"),[digits "021220012201220"]⟩]

theorem part3_ok : valid (digits "222102122102210") [digits "021220012201220"]
    part3 ((front false).bits >>> 273) 218 (digits "020000221022102") [digits "12002"]=true := by
  decide +kernel

def part4 : Route := [
  ⟨5,6,(digits "022102210221200"),[digits "21212220212202"]⟩,
  ⟨3,5,(digits "210222102122102"),[digits "2120122012212"]⟩,
  ⟨4,4,(digits "210020202020202"),[digits "1221212220122"]⟩,
  ⟨2,2,(digits "212121210212020"),[digits "021212212121212"]⟩,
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
  ⟨5,6,(digits "122121022221212"),[digits "02002020202"]⟩]

theorem part4_ok : valid (digits "122121022221212") [digits "02002020202"]
    part4 ((front false).bits >>> 358) 275 (digits "222102122102210") [digits "021220012201220"]=true := by
  decide +kernel

def part5 : Route := [
  ⟨4,3,pulse,[digits "0200002122202"]⟩,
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
    part5 ((front false).bits >>> 446) 343 (digits "122121022221212") [digits "02002020202"]=true := by
  decide +kernel

theorem verified : (front false).Sends 10 (marks .a) (delay (exchange false .a)) (middle (exchange false .a)) := by
  refine ⟨part0++(part1++(part2++(part3++(part4++(part5))))),?_,rfl,rfl⟩
  exact join part0_ok (join part1_ok (join part2_ok (join part3_ok (join part4_ok (part5_ok)))))

end LowA

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Positive
