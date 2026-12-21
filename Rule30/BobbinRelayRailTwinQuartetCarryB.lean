import Rule30.BobbinRelayRailTwinQuartetGate

/-! Carry on label B. Every listed alternative is checked. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.CarryB
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000

def part0 : Route := [
  ⟨3,4,(digits "121210212020002"),[digits "21202000020201222"]⟩,
  ⟨3,4,(digits "200212100021221"),[digits "02002122220122012"]⟩,
  ⟨2,4,(digits "102122102210222"),[digits "22120021202021221",digits "22120021202021222"]⟩,
  ⟨4,4,(digits "202020202210020"),[digits "12002020200012120"]⟩,
  ⟨4,4,(digits "222102122102210"),[digits "120122201220200212"]⟩,
  ⟨3,4,(digits "021212121212020"),[digits "020202020020212212"]⟩,
  ⟨2,4,(digits "212120222121222"),[digits "00020202021212121200",digits "0002020202121212121"]⟩,
  ⟨5,6,(digits "222121222212120"),[digits "012201222121220002"]⟩,
  ⟨6,5,(digits "212121210212020"),[digits "0200020202002020202"]⟩,
  ⟨5,5,(digits "212020021212121"),[digits "2001212121200202020"]⟩,
  ⟨3,3,pulse,[digits "12122202121212120122"]⟩,
  ⟨3,4,(digits "021221200212100"),[digits "21221212202021212212"]⟩]

theorem part0_ok : valid (digits "021221200212100") [digits "21221212202021212212"]
    part0 (Op.bits .carry >>> 0) 10 pulse [digits "020012122012121212"]=true := by
  decide +kernel

def part1 : Route := [
  ⟨4,5,(digits "210221200022102"),[digits "2021201222012212002"]⟩,
  ⟨4,3,(digits "002021221200212"),[digits "202002120122120021222"]⟩,
  ⟨8,9,(digits "200202210202020"),[digits "01212020012120202"]⟩,
  ⟨4,5,(digits "202020222120000"),[digits "02020202021221212"]⟩,
  ⟨4,5,(digits "202122120202020"),[digits "1202020212212002"]⟩,
  ⟨6,6,(digits "102222212002122"),[digits "121220201220202"]⟩,
  ⟨5,4,(digits "212002121000212"),[digits "2002122020202020"]⟩,
  ⟨5,5,(digits "212122102020002"),[digits "0001220202020202"]⟩,
  ⟨4,4,(digits "210202021212122"),[digits "0212121212122120"]⟩,
  ⟨6,5,(digits "121000202020202"),[digits "1212122212120202"]⟩,
  ⟨4,4,(digits "212121202002121"),[digits "01212121220212212"]⟩,
  ⟨6,6,(digits "200202122120021"),[digits "2021212121212222"]⟩]

theorem part1_ok : valid (digits "200202122120021") [digits "2021212121212222"]
    part1 (Op.bits .carry >>> 67) 61 (digits "021221200212100") [digits "21221212202021212212"]=true := by
  decide +kernel

def part2 : Route := [
  ⟨6,5,(digits "212022212122221"),[digits "0122201220121200"]⟩,
  ⟨4,4,(digits "022121221020200"),[digits "0121212020122202"]⟩,
  ⟨4,4,(digits "222102020212121"),[digits "02121222220212212"]⟩,
  ⟨5,5,(digits "122120002121212"),[digits "22212122012201220"]⟩,
  ⟨6,5,(digits "202020202210020"),[digits "02020201220202120"]⟩,
  ⟨6,5,(digits "221200022102210"),[digits "12122021222021221",digits "121220212220212220"]⟩,
  ⟨5,6,(digits "022102210221200"),[digits "20212212012121212"]⟩,
  ⟨3,2,(digits "121212020021212"),[digits "1222120021212220212"]⟩,
  ⟨4,4,(digits "121022121212122"),[digits "0020200012200002020"]⟩,
  ⟨3,3,(digits "222212120222121"),[digits "22012201212002120202"]⟩,
  ⟨5,5,(digits "122121022221212"),[digits "12200012200002122120"]⟩,
  ⟨3,7,(digits "121222212120222"),[digits "221200212202121212"]⟩]

theorem part2_ok : valid (digits "121222212120222") [digits "221200212202121212"]
    part2 (Op.bits .carry >>> 151) 122 (digits "200202122120021") [digits "2021212121212222"]=true := by
  decide +kernel

def part3 : Route := [
  ⟨4,4,(digits "021221200212100"),[digits "212120121220002020"]⟩,
  ⟨5,5,(digits "200212100021221"),[digits "122202012221212002"]⟩,
  ⟨6,6,(digits "222212120222121"),[digits "121212212012120202"]⟩,
  ⟨4,7,(digits "210212020002121"),[digits "1220122002121212"]⟩,
  ⟨4,6,(digits "121222212120222"),[digits "12122121212120"]⟩,
  ⟨4,4,(digits "121210212020002"),[digits "21212200020200"]⟩,
  ⟨4,5,(digits "222121222212120"),[digits "2012201220212"]⟩,
  ⟨3,4,(digits "002212120222121"),[digits "012202120200"]⟩,
  ⟨3,4,(digits "102210221200022"),[digits "1212122121200",digits "121212212121"]⟩,
  ⟨2,2,(digits "200202210202020"),[digits "12120202020202"]⟩,
  ⟨4,5,(digits "021212121212020"),[digits "0122021212212"]⟩,
  ⟨4,4,(digits "020200202210202"),[digits "1222012212002"]⟩]

theorem part3_ok : valid (digits "020200202210202") [digits "1222012212002"]
    part3 (Op.bits .carry >>> 229) 177 (digits "121222212120222") [digits "221200212202121212"]=true := by
  decide +kernel

def part4 : Route := [
  ⟨5,4,(digits "210020202020202"),[digits "12220200202020"]⟩,
  ⟨4,5,(digits "102210222102122"),[digits "0121202020202"]⟩,
  ⟨5,7,(digits "221200022102210"),[digits "212012212002",digits "21201221201"]⟩,
  ⟨4,3,(digits "021221200212002"),[digits "2021201220122"]⟩,
  ⟨3,4,(digits "020202210020202"),[digits "1221202020202"]⟩,
  ⟨3,5,(digits "202210202020200"),[digits "012200212020"]⟩,
  ⟨6,6,(digits "102210221200022"),[digits "12020202120"]⟩,
  ⟨3,3,(digits "222102122102210"),[digits "121212120202"]⟩,
  ⟨6,6,(digits "021221200212100"),[digits "12200212212"]⟩,
  ⟨5,4,(digits "200212100021221"),[digits "201221212002"]⟩,
  ⟨5,5,(digits "212210202000221"),[digits "0021221200202"]⟩,
  ⟨4,4,(digits "020202121212221"),[digits "02001212020202"]⟩]

theorem part4_ok : valid (digits "020202121212221") [digits "02001212020202"]
    part4 (Op.bits .carry >>> 300) 233 (digits "020200202210202") [digits "1222012212002"]=true := by
  decide +kernel

def part5 : Route := [
  ⟨5,5,(digits "200021212121221"),[digits "22020122012200"]⟩,
  ⟨3,2,(digits "212102120202221"),[digits "0202020000212212"]⟩,
  ⟨8,8,(digits "020212212002120"),[digits "2121202020202"]⟩,
  ⟨6,5,(digits "202221212222121"),[digits "002122120000"]⟩,
  ⟨4,3,(digits "121000212212002"),[digits "0020202122120"]⟩,
  ⟨4,4,(digits "221022102212000"),[digits "12202122020202"]⟩,
  ⟨7,7,(digits "221212222121202"),[digits "120021212220"]⟩,
  ⟨5,5,(digits "222121202221212"),[digits "121201220202"]⟩,
  ⟨4,7,(digits "212002121000212"),[digits "2020202020"]⟩,
  ⟨4,5,(digits "212000221022102"),[digits "212122120"]⟩,
  ⟨2,2,(digits "102020202002022"),[digits "12201212120",digits "12201212121",digits "122012121220"]⟩,
  ⟨2,3,(digits "212102120200021"),[digits "2121212121200",digits "212121212121",digits "2121212121220"]⟩]

theorem part5_ok : valid (digits "212102120200021") [digits "2121212121200",digits "212121212121",digits "2121212121220"]
    part5 (Op.bits .carry >>> 377) 289 (digits "020202121212221") [digits "02001212020202"]=true := by
  decide +kernel

def part6 : Route := [
  ⟨2,3,(digits "102212000221022"),[digits "212122202121",digits "2121222021220"]⟩,
  ⟨4,6,(digits "020212212002120"),[digits "02002122120"]⟩,
  ⟨4,4,(digits "022102212000221"),[digits "12020212002"]⟩,
  ⟨4,4,(digits "120020212212002"),[digits "20202122120"]⟩,
  ⟨6,6,(digits "121202221212222"),[digits "120001220"]⟩,
  ⟨2,2,(digits "002120020212212"),[digits "12121221212"]⟩,
  ⟨3,3,(digits "100202020202022"),[digits "122212002122"]⟩,
  ⟨5,6,(digits "212002120020212"),[digits "0202020202"]⟩,
  ⟨4,6,(digits "212000221022102"),[digits "21212212"]⟩,
  ⟨2,2,(digits "102020202002022"),[digits "1220121202",digits "122012121"]⟩,
  ⟨3,4,(digits "121221210222212"),[digits "0202020202"]⟩,
  ⟨2,3,(digits "002121000212212"),[digits "02021201212"]⟩]

theorem part6_ok : valid (digits "002121000212212") [digits "02021201212"]
    part6 (Op.bits .carry >>> 455) 345 (digits "212102120200021") [digits "2121212121200",digits "212121212121",digits "2121212121220"]=true := by
  decide +kernel

def part7 : Route := [
  ⟨2,4,(digits "021221022102221"),[digits "2120122012"]⟩,
  ⟨4,4,(digits "020202022100202"),[digits "1221212220"]⟩,
  ⟨5,5,(digits "120020212212002"),[digits "2020212212"]⟩,
  ⟨6,6,(digits "121202221212222"),[digits "120001220"]⟩,
  ⟨2,2,(digits "002120020212212"),[digits "12121221212"]⟩,
  ⟨3,3,(digits "100202020202022"),[digits "122212002122"]⟩,
  ⟨5,6,(digits "212002120020212"),[digits "0202020202"]⟩,
  ⟨4,6,(digits "212000221022102"),[digits "21212212"]⟩,
  ⟨2,2,(digits "102020202002022"),[digits "1220121202",digits "122012121"]⟩,
  ⟨3,4,(digits "121221210222212"),[digits "0202020202"]⟩,
  ⟨2,3,(digits "002121000212212"),[digits "02021201212"]⟩,
  ⟨2,4,(digits "021221022102221"),[digits "2120122012"]⟩]

theorem part7_ok : valid (digits "021221022102221") [digits "2120122012"]
    part7 (Op.bits .carry >>> 520) 394 (digits "002121000212212") [digits "02021201212"]=true := by
  decide +kernel

def part8 : Route := [
  ⟨4,4,(digits "020202022100202"),[digits "1221212220"]⟩,
  ⟨5,5,(digits "120020212212002"),[digits "2020212212"]⟩,
  ⟨6,6,(digits "121202221212222"),[digits "120001220"]⟩,
  ⟨2,2,(digits "002120020212212"),[digits "12121221212"]⟩,
  ⟨3,3,(digits "100202020202022"),[digits "122212002122"]⟩,
  ⟨5,6,(digits "212002120020212"),[digits "0202020202"]⟩,
  ⟨4,6,(digits "212000221022102"),[digits "21212212"]⟩,
  ⟨4,3,(digits "212212002120020"),[digits "20212121200",digits "2021212121"]⟩,
  ⟨2,4,(digits "212120200212121"),[digits "2012201220"]⟩,
  ⟨4,5,(digits "022102020202002"),[digits "0122020202"]⟩,
  ⟨4,5,(digits "121212120200212"),[digits "201212002"]⟩,
  ⟨5,4,(digits "221021221022102"),[digits "1212122012"]⟩]

theorem part8_ok : valid (digits "221021221022102") [digits "1212122012"]
    part8 (Op.bits .carry >>> 584) 443 (digits "021221022102221") [digits "2120122012"]=true := by
  decide +kernel

def part9 : Route := [
  ⟨2,4,(digits "222212121221210"),[digits "0200202020"]⟩,
  ⟨4,3,(digits "212102120202121"),[digits "02000021221",digits "020000212220"]⟩,
  ⟨3,3,(digits "120200021212102"),[digits "12201212121200",digits "1220121212121"]⟩,
  ⟨5,5,(digits "121212102120202"),[digits "121222212001",digits "1212222120021"]⟩,
  ⟨5,8,(digits "120200212121212"),[digits "2000202002",digits "200020201"]⟩,
  ⟨3,2,(digits "202121212102120"),[digits "020202122121",digits "020202122202"]⟩]

theorem part9_ok : valid (digits "202121212102120") [digits "020202122121",digits "020202122202"]
    part9 (Op.bits .carry >>> 656) 496 (digits "221021221022102") [digits "1212122012"]=true := by
  decide +kernel

theorem verified : Op.OK .carry .b := by
  refine ⟨part0++(part1++(part2++(part3++(part4++(part5++(part6++(part7++(part8++(part9))))))))),?_,rfl,rfl⟩
  exact join part0_ok (join part1_ok (join part2_ok (join part3_ok (join part4_ok (join part5_ok (join part6_ok (join part7_ok (join part8_ok (part9_ok)))))))))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.CarryB
