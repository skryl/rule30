import Rule30.BobbinRelayRailTwinQuartetGate

/-! Carry on label C. Every listed alternative is checked. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.CarryC
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000

def part0 : Route := [
  ⟨5,6,(digits "121212020021212"),[digits "2012201220"]⟩,
  ⟨4,5,(digits "202210202020200"),[digits "0122020202"]⟩,
  ⟨5,5,(digits "202020202210020"),[digits "1221212220"]⟩,
  ⟨5,5,(digits "212002021221200"),[digits "2020212212"]⟩,
  ⟨6,6,(digits "212120222121222"),[digits "120001220"]⟩,
  ⟨5,4,(digits "222121222212120"),[digits "0021221200"]⟩,
  ⟨4,3,(digits "100021221200212"),[digits "00202021221",digits "0020202122202"]⟩,
  ⟨5,5,(digits "210212020002121"),[digits "120200012200",digits "1202000122020"]⟩,
  ⟨5,8,pulse,[digits "121220202"]⟩,
  ⟨2,3,(digits "022102210221200"),[digits "1220202120",digits "1220202121"]⟩,
  ⟨2,4,(digits "212122121022121"),[digits "01212121200",digits "0121212121"]⟩,
  ⟨1,2,(digits "210221200022102"),[digits "20202020202"]⟩]

theorem part0_ok : valid (digits "210221200022102") [digits "20202020202"]
    part0 (Op.bits .carry >>> 0) 10 pulse [digits "020202122121",digits "020202122202"]=true := by
  decide +kernel

def part1 : Route := [
  ⟨4,3,(digits "002021221200212"),[digits "2020122021202",digits "202012202121"]⟩,
  ⟨6,7,(digits "120222121222212"),[digits "20012122000",digits "2001212201"]⟩,
  ⟨3,5,(digits "202221020212100"),[digits "1212020202"]⟩,
  ⟨3,4,(digits "002122121021212"),[digits "1212121200"]⟩,
  ⟨4,5,(digits "212121021221200"),[digits "122020202"]⟩,
  ⟨4,4,(digits "102222212002122"),[digits "122120202"]⟩,
  ⟨3,3,(digits "020202022100202"),[digits "1212201212"]⟩,
  ⟨5,5,(digits "120020212212002"),[digits "202120202"]⟩,
  ⟨2,2,(digits "020202221200002"),[digits "12002020122"]⟩,
  ⟨3,4,(digits "122102212121212"),[digits "20021212212"]⟩,
  ⟨5,4,(digits "121000202020202"),[digits "120021212220"]⟩,
  ⟨6,5,(digits "221022120002210"),[digits "002122120200"]⟩]

theorem part1_ok : valid (digits "221022120002210") [digits "002122120200"]
    part1 (Op.bits .carry >>> 73) 66 (digits "210221200022102") [digits "20202020202"]=true := by
  decide +kernel

def part2 : Route := [
  ⟨5,6,(digits "100221212022212"),[digits "02000012120"]⟩,
  ⟨3,2,(digits "210221022120002"),[digits "0202020202020"]⟩,
  ⟨3,4,(digits "022210212210221"),[digits "1212120001220"]⟩,
  ⟨4,4,(digits "210221021202222"),[digits "2002020212212"]⟩,
  ⟨3,3,(digits "020212212020202"),[digits "122220122202121",digits "122220122202122"]⟩,
  ⟨4,4,(digits "021210002020202"),[digits "120122120012120"]⟩,
  ⟨3,3,(digits "121212122121022"),[digits "201220000020202"]⟩,
  ⟨4,4,(digits "210212020212121"),[digits "121222021212212"]⟩,
  ⟨3,4,(digits "212100021221200"),[digits "200122000212212"]⟩,
  ⟨3,4,(digits "020202020202210"),[digits "122201220012120"]⟩,
  ⟨5,6,(digits "020202210020202"),[digits "02122120122202"]⟩,
  ⟨5,4,(digits "210020202020202"),[digits "12121212122020"]⟩]

theorem part2_ok : valid (digits "210020202020202") [digits "12121212122020"]
    part2 (Op.bits .carry >>> 145) 117 (digits "221022120002210") [digits "002122120200"]=true := by
  decide +kernel

def part3 : Route := [
  ⟨4,4,(digits "102210222102122"),[digits "12121200021221",digits "121212000212220"]⟩,
  ⟨6,5,(digits "212100021221200"),[digits "121202002020202"]⟩,
  ⟨3,4,(digits "020202020202210"),[digits "012201220200202"]⟩,
  ⟨5,8,(digits "020202210020202"),[digits "20201220000"]⟩,
  ⟨5,5,(digits "210020202020202"),[digits "1212120200"]⟩,
  ⟨2,2,(digits "212121210212020"),[digits "020012121212"]⟩,
  ⟨5,6,(digits "212020021212121"),[digits "2002120202"]⟩,
  ⟨6,7,(digits "021221200212002"),[digits "12122202"]⟩,
  ⟨4,4,(digits "210221200022102"),[digits "122201220"]⟩,
  ⟨4,4,(digits "002021221200212"),[digits "200212002"]⟩,
  ⟨4,5,(digits "102210221200022"),[digits "120021222"]⟩,
  ⟨4,4,(digits "212002021221200"),[digits "020201222"]⟩]

theorem part3_ok : valid (digits "212002021221200") [digits "020201222"]
    part3 (Op.bits .carry >>> 214) 165 (digits "210020202020202") [digits "12121212122020"]=true := by
  decide +kernel

def part4 : Route := [
  ⟨4,3,(digits "022102210221200"),[digits "122012221200",digits "12201222121"]⟩,
  ⟨2,3,(digits "020200202210202"),[digits "020202020202"]⟩,
  ⟨3,4,(digits "121022221212122"),[digits "1200012200212"]⟩,
  ⟨3,5,(digits "222212120222121"),[digits "120020212212"]⟩,
  ⟨3,3,(digits "120222121002212"),[digits "0122121221200"]⟩,
  ⟨4,5,(digits "212100021221200"),[digits "020020201220"]⟩,
  ⟨3,5,(digits "021221200212002"),[digits "12121212212"]⟩,
  ⟨2,3,(digits "121212020021212"),[digits "22021212121200",digits "2202121212121"]⟩,
  ⟨1,1,(digits "200212100021221"),[digits "0212121212121212"]⟩,
  ⟨2,3,(digits "102122102210222"),[digits "1200212212002122"]⟩,
  ⟨3,4,(digits "212121212020021"),[digits "020012121212121200",digits "02001212121212121"]⟩,
  ⟨2,4,(digits "120222121222212"),[digits "01220122012201220"]⟩]

theorem part4_ok : valid (digits "120222121222212") [digits "01220122012201220"]
    part4 (Op.bits .carry >>> 290) 223 (digits "212002021221200") [digits "020201222"]=true := by
  decide +kernel

def part5 : Route := [
  ⟨5,4,(digits "022221212122121"),[digits "212122121220122120"]⟩,
  ⟨8,7,(digits "210221200022102"),[digits "2122121212212002"]⟩,
  ⟨6,6,(digits "212210202000221"),[digits "212120020212002"]⟩,
  ⟨5,5,(digits "210221212121212"),[digits "020202121212120"]⟩,
  ⟨5,5,(digits "100020202020212"),[digits "01212121220202"]⟩,
  ⟨4,3,(digits "212120200212121"),[digits "0202021220212212"]⟩,
  ⟨5,6,(digits "021221022102221"),[digits "121201221212002"]⟩,
  ⟨7,5,(digits "202221212222121"),[digits "0212122121221200"]⟩,
  ⟨4,4,(digits "121000212212002"),[digits "1212020212212002"]⟩,
  ⟨3,5,(digits "202020202022100"),[digits "2020212122012201",digits "2020212122012202"]⟩,
  ⟨4,5,(digits "212120200212121"),[digits "212002122121221",digits "2120021221212220"]⟩,
  ⟨6,5,(digits "100202020202022"),[digits "0012202002020202"]⟩]

theorem part5_ok : valid (digits "100202020202022") [digits "0012202002020202"]
    part5 (Op.bits .carry >>> 346) 266 (digits "120222121222212") [digits "01220122012201220"]=true := by
  decide +kernel

def part6 : Route := [
  ⟨2,6,(digits "121212102120202"),[digits "002021201212120",digits "002021201212121"]⟩,
  ⟨4,4,(digits "202221212222121"),[digits "020122202121222"]⟩,
  ⟨4,4,(digits "121000212212002"),[digits "122120012120200"]⟩,
  ⟨4,4,(digits "121202221210022"),[digits "012201212212002"]⟩,
  ⟨6,7,(digits "120202121212102"),[digits "0020200212212"]⟩,
  ⟨5,6,(digits "121212120200212"),[digits "201221212002"]⟩,
  ⟨5,4,(digits "221021221022102"),[digits "121212222220"]⟩,
  ⟨3,4,(digits "212121212120200"),[digits "01222021212120",digits "01222021212121"]⟩,
  ⟨5,4,(digits "102221021221022"),[digits "02121212120001",digits "02121212120002"]⟩,
  ⟨4,4,(digits "100202020202022"),[digits "122212122012201",digits "122212122012202"]⟩,
  ⟨4,5,(digits "022102221021221"),[digits "01212220202020"]⟩,
  ⟨2,3,(digits "221210222212121"),[digits "120202012221212"]⟩]

theorem part6_ok : valid (digits "221210222212121") [digits "120202012221212"]
    part6 (Op.bits .carry >>> 432) 326 (digits "100202020202022") [digits "0012202002020202"]=true := by
  decide +kernel

def part7 : Route := [
  ⟨2,4,(digits "121000212212002"),[digits "12121200212212"]⟩,
  ⟨3,3,(digits "212212002120020"),[digits "2021212122012201",digits "2021212122012202"]⟩,
  ⟨2,4,(digits "212120200212121"),[digits "2012201212212121",digits "2012201212212122"]⟩,
  ⟨2,3,(digits "221212222121202"),[digits "2012122201220121",digits "20121222012201220"]⟩,
  ⟨3,4,(digits "022121202221210"),[digits "01222020122021202",digits "0122202012202121"]⟩,
  ⟨4,4,(digits "212002121000212"),[digits "02012201222012202",digits "0201220122201221"]⟩,
  ⟨4,5,(digits "210022121202221"),[digits "01220122222021202",digits "0122012222202121"]⟩,
  ⟨4,4,(digits "212212002121000"),[digits "12200212212020000",digits "1220021221202001"]⟩,
  ⟨3,3,(digits "002120020212212"),[digits "12121202012212002"]⟩,
  ⟨5,4,(digits "000212212002121"),[digits "121220122020122000"]⟩,
  ⟨4,6,(digits "202221210022121"),[digits "2012121212120200"]⟩,
  ⟨4,5,(digits "121000212212002"),[digits "121212122021221",digits "1212121220212220"]⟩]

theorem part7_ok : valid (digits "121000212212002") [digits "121212122021221",digits "1212121220212220"]
    part7 (Op.bits .carry >>> 504) 381 (digits "221210222212121") [digits "120202012221212"]=true := by
  decide +kernel

def part8 : Route := [
  ⟨4,4,(digits "121202221210022"),[digits "01212121201212121",digits "0121212120121221"]⟩,
  ⟨4,5,(digits "002121000212212"),[digits "0202120021221200",digits "020212002122121"]⟩,
  ⟨2,4,(digits "021221022102221"),[digits "212012220122012"]⟩,
  ⟨4,4,(digits "020202022100202"),[digits "122121212220202"]⟩,
  ⟨6,6,(digits "210022121202221"),[digits "0122012212002"]⟩,
  ⟨5,5,(digits "121202221212222"),[digits "1200121202000"]⟩,
  ⟨5,4,(digits "210222212121221"),[digits "1200212122000"]⟩,
  ⟨4,4,(digits "121212102120202"),[digits "1212220212212"]⟩,
  ⟨4,5,(digits "221210222212121"),[digits "120202020202"]⟩,
  ⟨6,6,(digits "221022102221021"),[digits "02122120002"]⟩,
  ⟨6,7,(digits "002121000212212"),[digits "020212002"]⟩,
  ⟨5,6,(digits "021212102120200"),[digits "21212200"]⟩]

theorem part8_ok : valid (digits "021212102120200") [digits "21212200"]
    part8 (Op.bits .carry >>> 568) 430 (digits "121000212212002") [digits "121212122021221",digits "1212121220212220"]=true := by
  decide +kernel

def part9 : Route := [
  ⟨4,4,(digits "202221212222121"),[digits "12212002"]⟩,
  ⟨1,2,(digits "221021221022102"),[digits "121212120"]⟩,
  ⟨4,5,(digits "202020202022100"),[digits "021202020"]⟩,
  ⟨4,3,(digits "102221021221022"),[digits "0212122120"]⟩,
  ⟨4,4,(digits "100202020202022"),[digits "12221212121",digits "122212121222"]⟩,
  ⟨3,4,(digits "020202002022102"),[digits "202120121202",digits "20212012121"]⟩,
  ⟨3,4,(digits "221210222212121"),[digits "120202020202"]⟩,
  ⟨4,5,(digits "202121212102120"),[digits "02020202002"]⟩]

theorem part9_ok : valid (digits "202121212102120") [digits "02020202002"]
    part9 (Op.bits .carry >>> 647) 490 (digits "021212102120200") [digits "21212200"]=true := by
  decide +kernel

theorem verified : Op.OK .carry .c := by
  refine ⟨part0++(part1++(part2++(part3++(part4++(part5++(part6++(part7++(part8++(part9))))))))),?_,rfl,rfl⟩
  exact join part0_ok (join part1_ok (join part2_ok (join part3_ok (join part4_ok (join part5_ok (join part6_ok (join part7_ok (join part8_ok (part9_ok)))))))))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.CarryC
