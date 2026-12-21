import Rule30.BobbinRelayRailTwinQuartetGate

/-! Carry on label D. Every listed alternative is checked. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.CarryD
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 120000000
set_option maxRecDepth 16000

def part0 : Route := [
  ⟨6,6,(digits "020202210020202"),[digits "1222021221212002"]⟩,
  ⟨5,7,(digits "002021221200212"),[digits "12121212212012"]⟩,
  ⟨3,3,(digits "202020202210020"),[digits "120121212121222"]⟩,
  ⟨4,4,(digits "222102122102210"),[digits "1200212212002122"]⟩,
  ⟨3,4,(digits "021212121212020"),[digits "020012121212121200",digits "02001212121212121"]⟩,
  ⟨1,3,(digits "021221200212100"),[digits "20202020202020202"]⟩,
  ⟨4,5,(digits "210221200022102"),[digits "2020122021212212"]⟩,
  ⟨6,4,(digits "100021221200212"),[digits "2012212120200002"]⟩,
  ⟨3,4,(digits "221200212002021"),[digits "2020202020202001",digits "20202020202020020"]⟩,
  ⟨4,4,(digits "221200022102210"),[digits "21221212020202020"]⟩,
  ⟨3,3,(digits "021212121212020"),[digits "0020201221212121200",digits "002020122121212121"]⟩,
  ⟨2,3,(digits "212120222121222"),[digits "12121212121212121212"]⟩]

theorem part0_ok : valid (digits "212120222121222") [digits "12121212121212121212"]
    part0 (Op.bits .carry >>> 0) 10 pulse [digits "020012202121221212"]=true := by
  decide +kernel

def part1 : Route := [
  ⟨4,7,(digits "200212100021221"),[digits "21221200212212002"]⟩,
  ⟨7,10,(digits "212121212020021"),[digits "1200212212002"]⟩,
  ⟨2,3,(digits "120222121222212"),[digits "020122021212202",digits "02012202121221"]⟩,
  ⟨5,6,(digits "212121200221000"),[digits "2121221202001",digits "2121221202002"]⟩,
  ⟨5,5,(digits "202122120202020"),[digits "012121202002"]⟩,
  ⟨4,5,(digits "212100020202020"),[digits "122012120202"]⟩,
  ⟨3,3,(digits "212121221210221"),[digits "2020122220122"]⟩,
  ⟨3,4,(digits "202221212222121"),[digits "2012201220212"]⟩,
  ⟨5,4,(digits "121212002210002"),[digits "1212121200202"]⟩,
  ⟨5,7,(digits "021221202020202"),[digits "0021221200"]⟩,
  ⟨6,5,(digits "022222120021221"),[digits "2120020201",digits "21200202021"]⟩,
  ⟨4,6,(digits "221022120002210"),[digits "122021201",digits "122021202"]⟩]

theorem part1_ok : valid (digits "221022120002210") [digits "122021201",digits "122021202"]
    part1 (Op.bits .carry >>> 68) 60 (digits "212120222121222") [digits "12121212121212121212"]=true := by
  decide +kernel

def part2 : Route := [
  ⟨4,5,(digits "200202122120021"),[digits "12212120"]⟩,
  ⟨5,7,(digits "122120021210002"),[digits "122202"]⟩,
  ⟨4,3,(digits "020222102021210"),[digits "12202122"]⟩,
  ⟨4,5,(digits "100202121221212"),[digits "1212002"]⟩,
  ⟨4,5,(digits "020202002021210"),[digits "2122202"]⟩,
  ⟨4,4,(digits "200212120222121"),[digits "12020202"]⟩,
  ⟨4,3,(digits "221200212100021"),[digits "201212002"]⟩,
  ⟨4,4,(digits "221200022102210"),[digits "01220122201",digits "0122012221"]⟩,
  ⟨4,4,(digits "020202020202210"),[digits "201220122000",digits "20122012201"]⟩,
  ⟨2,3,(digits "121210212020212"),[digits "2012122121212"]⟩,
  ⟨3,3,(digits "200212100021221"),[digits "12221200212212"]⟩,
  ⟨2,3,(digits "020021212121212"),[digits "002122001220122"]⟩]

theorem part2_ok : valid (digits "020021212121212") [digits "002122001220122"]
    part2 (Op.bits .carry >>> 145) 125 (digits "221022120002210") [digits "122021201",digits "122021202"]=true := by
  decide +kernel

def part3 : Route := [
  ⟨3,6,(digits "212121210212020"),[digits "12121202020202",digits "1212120202021"]⟩,
  ⟨2,4,(digits "120222121002212"),[digits "20212012121202",digits "2021201212121"]⟩,
  ⟨3,5,(digits "221200022102210"),[digits "20202012221",digits "2020201222201"]⟩,
  ⟨4,4,(digits "020202020202210"),[digits "000212212002"]⟩,
  ⟨4,7,(digits "121212020021212"),[digits "1220012122"]⟩,
  ⟨4,5,(digits "121022121212122"),[digits "020012120"]⟩,
  ⟨4,3,(digits "212121210212020"),[digits "0202021221",digits "02020212220"]⟩,
  ⟨4,5,(digits "122121022221212"),[digits "0202020202"]⟩,
  ⟨2,3,(digits "212100021221200"),[digits "02021201212"]⟩,
  ⟨2,4,(digits "122102210222102"),[digits "2120122012"]⟩,
  ⟨4,4,(digits "020202210020202"),[digits "1221212220"]⟩,
  ⟨5,5,(digits "002021221200212"),[digits "2020212212"]⟩]

theorem part3_ok : valid (digits "002021221200212") [digits "2020212212"]
    part3 (Op.bits .carry >>> 213) 174 (digits "020021212121212") [digits "002122001220122"]=true := by
  decide +kernel

def part4 : Route := [
  ⟨6,6,(digits "120222121222212"),[digits "120001220"]⟩,
  ⟨2,2,(digits "212002021221200"),[digits "12121221212"]⟩,
  ⟨3,3,(digits "020202020202210"),[digits "122212002122"]⟩,
  ⟨5,6,(digits "200212002021221"),[digits "0202020202"]⟩,
  ⟨4,6,(digits "200022102210221"),[digits "21212212"]⟩,
  ⟨2,2,(digits "202020200202210"),[digits "1220121202",digits "122012121"]⟩,
  ⟨3,4,(digits "122121022221212"),[digits "0202020202"]⟩,
  ⟨2,3,(digits "212100021221200"),[digits "02021201212"]⟩,
  ⟨2,4,(digits "122102210222102"),[digits "2120122012"]⟩,
  ⟨4,4,(digits "020202210020202"),[digits "1221212220"]⟩,
  ⟨5,5,(digits "002021221200212"),[digits "2020212212"]⟩,
  ⟨6,6,(digits "120222121222212"),[digits "120001220"]⟩]

theorem part4_ok : valid (digits "120222121222212") [digits "120001220"]
    part4 (Op.bits .carry >>> 278) 229 (digits "002021221200212") [digits "2020212212"]=true := by
  decide +kernel

def part5 : Route := [
  ⟨2,2,(digits "212002021221200"),[digits "12121221212"]⟩,
  ⟨2,3,(digits "021212121212020"),[digits "20012201220"]⟩,
  ⟨5,5,(digits "121212020021212"),[digits "1212122000"]⟩,
  ⟨3,4,(digits "212020212121210"),[digits "2020202020"]⟩,
  ⟨3,4,(digits "212210202000221"),[digits "0200202020"]⟩,
  ⟨3,4,(digits "021212212121002"),[digits "2020202122"]⟩,
  ⟨5,4,(digits "210022121222102"),[digits "22021201212"]⟩,
  ⟨3,5,(digits "121202221212002"),[digits "122221212"]⟩,
  ⟨4,4,(digits "002121000212212"),[digits "020201222"]⟩,
  ⟨5,5,(digits "021212102120200"),[digits "0012200212"]⟩,
  ⟨5,5,(digits "102120202121212"),[digits "020202020"]⟩,
  ⟨3,2,(digits "121000212212002"),[digits "01220021202",digits "0122002121"]⟩]

theorem part5_ok : valid (digits "121000212212002") [digits "01220021202",digits "0122002121"]
    part5 (Op.bits .carry >>> 346) 280 (digits "120222121222212") [digits "120001220"]=true := by
  decide +kernel

def part6 : Route := [
  ⟨3,4,(digits "202020202022100"),[digits "20202020202"]⟩,
  ⟨4,5,(digits "212120200212121"),[digits "21201222012"]⟩,
  ⟨5,4,(digits "200212121212120"),[digits "000202012212"]⟩,
  ⟨3,7,(digits "121212102120202"),[digits "000212212"]⟩,
  ⟨6,6,(digits "221210221212121"),[digits "01212002"]⟩,
  ⟨4,3,(digits "202121212102120"),[digits "02001212002",digits "0200121201"]⟩,
  ⟨6,6,(digits "202022100202020"),[digits "122202002"]⟩,
  ⟨5,7,(digits "020212212002120"),[digits "1212212"]⟩,
  ⟨3,3,(digits "020202022100202"),[digits "12002122"]⟩,
  ⟨3,3,(digits "002022102020202"),[digits "122020202"]⟩,
  ⟨4,5,(digits "212121212120200"),[digits "02020200"]⟩,
  ⟨4,5,(digits "202002022102020"),[digits "1212212"]⟩]

theorem part6_ok : valid (digits "202002022102020") [digits "1212212"]
    part6 (Op.bits .carry >>> 413) 327 (digits "121000212212002") [digits "01220021202",digits "0122002121"]=true := by
  decide +kernel

def part7 : Route := [
  ⟨4,3,(digits "200212121212120"),[digits "12121200"]⟩,
  ⟨4,4,(digits "020202002022102"),[digits "020202020"]⟩,
  ⟨2,3,(digits "102120200021212"),[digits "122000202"]⟩,
  ⟨2,5,(digits "212000221022102"),[digits "20202120",digits "20202121"]⟩,
  ⟨4,3,(digits "212212002120020"),[digits "202012220",digits "202012221"]⟩,
  ⟨5,6,(digits "002121000212212"),[digits "02002020"]⟩,
  ⟨3,5,(digits "020212212002120"),[digits "12121200",digits "1212121"]⟩,
  ⟨2,3,(digits "121212120200212"),[digits "22021212"]⟩,
  ⟨3,2,(digits "102120202121212"),[digits "0202020202"]⟩,
  ⟨3,5,(digits "200021212102120"),[digits "222012212"]⟩,
  ⟨2,3,(digits "221022102212000"),[digits "121212121200",digits "12121212121"]⟩,
  ⟨3,4,(digits "102221021221022"),[digits "12121220202"]⟩]

theorem part7_ok : valid (digits "102221021221022") [digits "12121220202"]
    part7 (Op.bits .carry >>> 487) 385 (digits "202002022102020") [digits "1212212"]=true := by
  decide +kernel

def part8 : Route := [
  ⟨4,3,(digits "100202020202022"),[digits "2020201220212"]⟩,
  ⟨4,4,(digits "022102221021221"),[digits "2012200002020"]⟩,
  ⟨5,7,(digits "212000221022102"),[digits "20202001212"]⟩,
  ⟨6,5,(digits "212102120200021"),[digits "2120200002"]⟩,
  ⟨3,4,(digits "002121000212212"),[digits "0200212221",digits "02002122220"]⟩,
  ⟨5,6,(digits "021212102120200"),[digits "20121221202",digits "2012122121"]⟩,
  ⟨2,3,(digits "022102212000221"),[digits "12220122000",digits "1222012201"]⟩,
  ⟨2,2,(digits "002022102020202"),[digits "122020020202"]⟩,
  ⟨4,5,(digits "212121212120200"),[digits "02020202002"]⟩,
  ⟨4,5,(digits "202002022102020"),[digits "1212212002"]⟩,
  ⟨3,3,(digits "210222212121221"),[digits "212122012201",digits "2121220122020"]⟩,
  ⟨3,3,(digits "222121202221212"),[digits "0212121212121",digits "02121212121222"]⟩]

theorem part8_ok : valid (digits "222121202221212") [digits "0212121212121",digits "02121212121222"]
    part8 (Op.bits .carry >>> 548) 431 (digits "102221021221022") [digits "12121220202"]=true := by
  decide +kernel

def part9 : Route := [
  ⟨3,3,(digits "202221210022121"),[digits "12020012120200"]⟩,
  ⟨5,7,(digits "212222121202221"),[digits "120020212212"]⟩,
  ⟨3,3,(digits "121202221210022"),[digits "0122121221200"]⟩,
  ⟨4,5,(digits "002121000212212"),[digits "020020201220"]⟩,
  ⟨3,5,(digits "020212212002120"),[digits "12121212212"]⟩,
  ⟨2,3,(digits "121212120200212"),[digits "22021212121200",digits "2202121212121"]⟩,
  ⟨1,1,(digits "212002121000212"),[digits "0212121212121212"]⟩,
  ⟨2,3,(digits "221021221022102"),[digits "1200212212002122"]⟩,
  ⟨3,4,(digits "212121212120200"),[digits "020012121212121200",digits "02001212121212121"]⟩,
  ⟨2,4,(digits "121202221212222"),[digits "01220122012201220"]⟩,
  ⟨3,3,(digits "221210022121202"),[digits "201220212212120202"]⟩,
  ⟨8,6,(digits "022102221021221"),[digits "20122000020201220"]⟩]

theorem part9_ok : valid (digits "022102221021221") [digits "20122000020201220"]
    part9 (Op.bits .carry >>> 617) 481 (digits "222121202221212") [digits "0212121212121",digits "02121212121222"]=true := by
  decide +kernel

def part10 : Route := [
  ⟨4,6,(digits "022100202020202"),[digits "1212120021220212"]⟩,
  ⟨2,2,(digits "202121212102120"),[digits "020012122012121212"]⟩]

theorem part10_ok : valid (digits "202121212102120") [digits "020012122012121212"]
    part10 (Op.bits .carry >>> 680) 528 (digits "022102221021221") [digits "20122000020201220"]=true := by
  decide +kernel

theorem verified : Op.OK .carry .d := by
  refine ⟨part0++(part1++(part2++(part3++(part4++(part5++(part6++(part7++(part8++(part9++(part10)))))))))),?_,rfl,rfl⟩
  exact join part0_ok (join part1_ok (join part2_ok (join part3_ok (join part4_ok (join part5_ok (join part6_ok (join part7_ok (join part8_ok (join part9_ok (part10_ok))))))))))

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.CarryD
