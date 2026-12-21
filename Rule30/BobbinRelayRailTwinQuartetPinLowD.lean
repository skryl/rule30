import Rule30.BobbinRelayRailTwinQuartetPin

/-! Low transfer on label D. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Positive
open RingScan Carry Shadow.Control Counter Growth Stage
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 21000

namespace LowD

def part0 : Route := [
  ⟨1,3,(digits "020202020202210"),[digits "00020200212201220"]⟩,
  ⟨4,7,(digits "210222102122102"),[digits "021212120200212"]⟩,
  ⟨4,5,(digits "222102210212022"),[digits "21212201220122000",digits "2121220122012201",digits "2121220122012202"]⟩,
  ⟨3,3,(digits "020202122120202"),[digits "01212120021212120",digits "01212120021212121"]⟩,
  ⟨3,5,(digits "121221200021212"),[digits "2020202020202020"]⟩,
  ⟨4,3,(digits "221212121221210"),[digits "20201220212122120"]⟩,
  ⟨4,4,(digits "212102120202121"),[digits "12212001212020202"]⟩,
  ⟨4,5,(digits "210222212121221"),[digits "2212012121212222"]⟩,
  ⟨4,4,(digits "121212102120202"),[digits "0202122220122212"]⟩,
  ⟨5,5,(digits "120200212121212"),[digits "2120021221212002"]⟩,
  ⟨4,3,(digits "102020202002022"),[digits "12220200121202002"]⟩,
  ⟨6,6,(digits "102212000221022"),[digits "21212121221212120"]⟩,
  ⟨6,7,(digits "021212102120200"),[digits "212012121212202"]⟩,
  ⟨4,4,(digits "202221212222121"),[digits "1220121221212212"]⟩,
  ⟨4,4,(digits "121000212212002"),[digits "02122120001212020"]⟩]

theorem part0_ok : valid (digits "121000212212002") [digits "02122120001212020"]
    part0 ((front false).bits >>> 0) 10 pulse [digits "020012202121221212"]=true := by
  decide +kernel

def part1 : Route := [
  ⟨4,4,(digits "202121002022210"),[digits "12202020202020202"]⟩,
  ⟨4,4,(digits "122121210020212"),[digits "22020122021212212"]⟩,
  ⟨3,5,(digits "212212002121210"),[digits "000212221212220"]⟩,
  ⟨6,5,(digits "021202022212121"),[digits "1220121212002120"]⟩,
  ⟨3,5,(digits "210002122120021"),[digits "122212121222012"]⟩,
  ⟨3,3,(digits "122120021200202"),[digits "2021212220212212"]⟩,
  ⟨4,4,(digits "102121200212212"),[digits "1212120202020202"]⟩,
  ⟨4,5,(digits "122120021212102"),[digits "1220212212120202"]⟩,
  ⟨5,5,(digits "222121200212120"),[digits "1202021220122000"]⟩,
  ⟨4,3,(digits "100021221200212"),[digits "201212012120202020"]⟩,
  ⟨4,4,(digits "102210221200022"),[digits "012201220201220212"]⟩,
  ⟨5,4,(digits "221200022102210"),[digits "122120020202122220"]⟩,
  ⟨4,5,(digits "020202020202210"),[digits "120020212121212212"]⟩,
  ⟨4,3,(digits "210222102122102"),[digits "0212212121212012121202",digits "021221212121201212121"]⟩,
  ⟨5,6,(digits "200022102210221"),[digits "2121222021212120001",digits "21212220212121200021"]⟩]

theorem part1_ok : valid (digits "200022102210221") [digits "2121222021212120001",digits "21212220212121200021"]
    part1 ((front false).bits >>> 90) 78 (digits "121000212212002") [digits "02122120001212020"]=true := by
  decide +kernel

def part2 : Route := [
  ⟨5,7,(digits "212100202221020"),[digits "200121202001212002",digits "20012120200121201"]⟩,
  ⟨4,5,(digits "212121002021212"),[digits "22121221201220122"]⟩,
  ⟨4,5,(digits "212100202020020"),[digits "2021212221212002"]⟩,
  ⟨5,4,(digits "120202221212102"),[digits "020202122012121212"]⟩,
  ⟨5,5,(digits "121212102120202"),[digits "002021201220200202"]⟩,
  ⟨4,3,(digits "202221212222121"),[digits "2212000012121212212"]⟩,
  ⟨3,3,(digits "212000221022102"),[digits "12222222121220012120"]⟩,
  ⟨3,4,(digits "221022102221021"),[digits "12020002020021212212"]⟩,
  ⟨4,8,(digits "202022100202020"),[digits "2020021212220122"]⟩,
  ⟨4,4,(digits "021221022102221"),[digits "1200121202000202"]⟩,
  ⟨5,8,(digits "022102212000221"),[digits "1220122012220"]⟩,
  ⟨7,8,(digits "121212002210002"),[digits "20002122120"]⟩,
  ⟨6,5,(digits "212120221022102"),[digits "00212212002"]⟩,
  ⟨5,6,(digits "022222120021221"),[digits "02020012120"]⟩,
  ⟨4,4,(digits "221022120002210"),[digits "01220122120"]⟩]

theorem part2_ok : valid (digits "221022120002210") [digits "01220122120"]
    part2 ((front false).bits >>> 182) 143 (digits "200022102210221") [digits "2121222021212120001",digits "21212220212121200021"]=true := by
  decide +kernel

def part3 : Route := [
  ⟨3,4,(digits "210212210221022"),[digits "02122121212"]⟩,
  ⟨4,4,(digits "020202020221002"),[digits "12220212122"]⟩,
  ⟨5,4,(digits "020221002020202"),[digits "01220200202"]⟩,
  ⟨2,2,(digits "202021212121021"),[digits "1212121201212"]⟩,
  ⟨4,5,(digits "121212212102222"),[digits "120122012212"]⟩,
  ⟨4,5,(digits "021202021212121"),[digits "020021201212"]⟩,
  ⟨4,3,(digits "212120022100021"),[digits "1212121212120"]⟩,
  ⟨3,5,(digits "102020212121222"),[digits "202020202020"]⟩,
  ⟨3,4,(digits "202002021210020"),[digits "212201212212"]⟩,
  ⟨5,4,(digits "121210212020222"),[digits "0201221212002"]⟩,
  ⟨6,6,(digits "202210202020200"),[digits "212001212212"]⟩,
  ⟨3,3,(digits "221212122121022"),[digits "0212220212012"]⟩,
  ⟨3,3,(digits "120222121222212"),[digits "12122220212212"]⟩,
  ⟨6,6,(digits "021212121212020"),[digits "201212020202"]⟩,
  ⟨3,4,(digits "121210212020212"),[digits "002122220122"]⟩]

theorem part3_ok : valid (digits "121210212020212") [digits "002122220122"]
    part3 ((front false).bits >>> 280) 222 (digits "221022120002210") [digits "01220122120"]=true := by
  decide +kernel

def part4 : Route := [
  ⟨4,5,(digits "121022221212122"),[digits "02001220202"]⟩,
  ⟨3,3,(digits "222212120222121"),[digits "1220012200212"]⟩,
  ⟨4,5,(digits "210212020002121"),[digits "212002122120"]⟩,
  ⟨6,5,(digits "210202020200202"),[digits "122220122202"]⟩,
  ⟨4,4,(digits "121212020021212"),[digits "2001212120202"]⟩,
  ⟨4,4,(digits "202210202020200"),[digits "2021201212002"]⟩,
  ⟨4,7,(digits "212121212020021"),[digits "20122012202"]⟩,
  ⟨4,3,(digits "200202210202020"),[digits "1220122001220"]⟩,
  ⟨2,3,(digits "020002121210212"),[digits "21212121221212"]⟩,
  ⟨3,4,(digits "021221200212100"),[digits "02021200212212"]⟩,
  ⟨5,6,(digits "212020002121210"),[digits "2121220002020"]⟩,
  ⟨3,3,(digits "100021221200212"),[digits "02012201212212"]⟩,
  ⟨4,5,(digits "120222121002212"),[digits "0122012212002"]⟩,
  ⟨5,5,(digits "121222212120222"),[digits "1200121202000"]⟩,
  ⟨5,4,(digits "212122121022221"),[digits "1200212122000"]⟩]

theorem part4_ok : valid (digits "212122121022221") [digits "1200212122000"]
    part4 ((front false).bits >>> 368) 284 (digits "121210212020212") [digits "002122220122"]=true := by
  decide +kernel

def part5 : Route := [
  ⟨4,4,(digits "212020212121210"),[digits "1212220212212"]⟩,
  ⟨4,5,(digits "221212122121022"),[digits "120202020202"]⟩,
  ⟨6,6,(digits "222102122102210"),[digits "02122120002"]⟩,
  ⟨4,5,(digits "020202020202210"),[digits "122120020202",digits "12212002021"]⟩,
  ⟨4,6,(digits "210222102122102"),[digits "2120122201",digits "212012221"]⟩,
  ⟨5,5,(digits "200022102210221"),[digits "1202020200",digits "120202021"]⟩,
  ⟨3,3,(digits "102210222102122"),[digits "1212121200",digits "1212121202"]⟩,
  ⟨3,4,(digits "212020021212121"),[digits "01222121200",digits "0122212121"]⟩,
  ⟨3,3,pulse,[digits "020002020122",digits "02000202020"]⟩]

theorem part5_ok : valid pulse [digits "020002020122",digits "02000202020"]
    part5 ((front false).bits >>> 458) 350 (digits "212122121022221") [digits "1200212122000"]=true := by
  decide +kernel

theorem verified : (front false).Sends 10 (marks .d) (delay (exchange false .d)) (middle (exchange false .d)) := by
  refine ⟨part0++(part1++(part2++(part3++(part4++(part5))))),?_,rfl,rfl⟩
  exact join part0_ok (join part1_ok (join part2_ok (join part3_ok (join part4_ok (part5_ok)))))

end LowD

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Positive
