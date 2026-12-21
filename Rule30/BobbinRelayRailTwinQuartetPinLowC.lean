import Rule30.BobbinRelayRailTwinQuartetPin

/-! Low transfer on label C. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Positive
open RingScan Carry Shadow.Control Counter Growth Stage
set_option Elab.async false
set_option maxHeartbeats 180000000
set_option maxRecDepth 21000

namespace LowC

def part0 : Route := [
  ⟨5,8,(digits "121210212020212"),[digits "121200"]⟩,
  ⟨5,6,(digits "000202020222120"),[digits "122000",digits "12201"]⟩,
  ⟨3,3,(digits "121212210221212"),[digits "020202"]⟩,
  ⟨3,3,(digits "222102210022121"),[digits "2012212"]⟩,
  ⟨4,4,(digits "202221212102120"),[digits "12122202"]⟩,
  ⟨5,6,(digits "212102120202121"),[digits "2220212"]⟩,
  ⟨4,3,(digits "210222212121221"),[digits "21212120"]⟩,
  ⟨3,3,(digits "222121202221212"),[digits "021212212"]⟩,
  ⟨3,3,(digits "202221210022121"),[digits "1202000202"]⟩,
  ⟨3,6,(digits "212000221022102"),[digits "20200202"]⟩,
  ⟨4,3,(digits "212212002120020"),[digits "2020202020"]⟩,
  ⟨4,5,(digits "102212000221022"),[digits "212122120"]⟩,
  ⟨3,5,(digits "021221022102221"),[digits "21200212"]⟩,
  ⟨4,4,(digits "020202022100202"),[digits "12212002"]⟩,
  ⟨3,3,(digits "221210221212121"),[digits "2020202020"]⟩]

theorem part0_ok : valid (digits "221210221212121") [digits "2020202020"]
    part0 ((front false).bits >>> 0) 10 pulse [digits "020202122121",digits "020202122202"]=true := by
  decide +kernel

def part1 : Route := [
  ⟨4,4,(digits "202121212102120"),[digits "1221202020"]⟩,
  ⟨4,4,(digits "002210002121212"),[digits "1212121222"]⟩,
  ⟨4,7,(digits "212121212122102"),[digits "0122012"]⟩,
  ⟨3,2,(digits "221212221022100"),[digits "002122202"]⟩,
  ⟨4,4,(digits "021202022212121"),[digits "121212212"]⟩,
  ⟨4,7,(digits "122221212022212"),[digits "021220"]⟩,
  ⟨2,3,(digits "122120021200202"),[digits "1221212"]⟩,
  ⟨5,6,(digits "221212100202121"),[digits "21222"]⟩,
  ⟨4,3,(digits "021210020202002"),[digits "012120"]⟩,
  ⟨5,6,(digits "212020222121210"),[digits "20212"]⟩,
  ⟨4,4,(digits "222212120222121"),[digits "12002"]⟩,
  ⟨4,5,(digits "221200212100021"),[digits "2002"]⟩,
  ⟨5,6,(digits "212100021221200"),[digits "2001",digits "20021"]⟩,
  ⟨4,5,(digits "022102210221200"),[digits "1200",digits "121"]⟩,
  ⟨2,3,(digits "020200202210202"),[digits "1212"]⟩]

theorem part1_ok : valid (digits "020200202210202") [digits "1212"]
    part1 ((front false).bits >>> 86) 75 (digits "221210221212121") [digits "2020202020"]=true := by
  decide +kernel

def part2 : Route := [
  ⟨2,2,(digits "212020002121210"),[digits "12212"]⟩,
  ⟨3,3,(digits "100021221200212"),[digits "212212"]⟩,
  ⟨4,4,(digits "212100202221020"),[digits "2121222"]⟩,
  ⟨4,5,(digits "212121002021212"),[digits "212212"]⟩,
  ⟨3,3,(digits "221200212121021"),[digits "0212212"]⟩,
  ⟨5,5,(digits "221212002121202"),[digits "1212212"]⟩,
  ⟨2,3,(digits "100202020202022"),[digits "1212121200",digits "121212121"]⟩,
  ⟨3,4,(digits "212121221210221"),[digits "121220202"]⟩,
  ⟨2,3,(digits "212002121000212"),[digits "2002020122"]⟩,
  ⟨2,3,(digits "120200212121212"),[digits "0202120202"]⟩,
  ⟨4,5,(digits "102020202002022"),[digits "12020202"]⟩,
  ⟨4,3,(digits "212120200212121"),[digits "121200202"]⟩,
  ⟨4,4,(digits "022102020202002"),[digits "020202002"]⟩,
  ⟨4,7,(digits "121212120200212"),[digits "222212"]⟩,
  ⟨4,3,(digits "002022102020202"),[digits "12222012"]⟩]

theorem part2_ok : valid (digits "002022102020202") [digits "12222012"]
    part2 ((front false).bits >>> 174) 144 (digits "020200202210202") [digits "1212"]=true := by
  decide +kernel

def part3 : Route := [
  ⟨3,2,(digits "121212002210002"),[digits "1212020202"]⟩,
  ⟨3,5,(digits "210202021212122"),[digits "202021220"]⟩,
  ⟨3,4,(digits "020200202121002"),[digits "212202122"]⟩,
  ⟨3,3,(digits "022222120021221"),[digits "1221212212"]⟩,
  ⟨2,2,(digits "212121202002121"),[digits "12220212212"]⟩,
  ⟨3,4,(digits "021202021212121"),[digits "01220012120"]⟩,
  ⟨3,3,(digits "000212121021202"),[digits "2122012121200",digits "212201212121"]⟩,
  ⟨3,3,(digits "122120021210002"),[digits "1212002122120"]⟩,
  ⟨3,4,(digits "020221002020202"),[digits "0122020202020"]⟩,
  ⟨6,9,(digits "221212022212100"),[digits "121212200"]⟩,
  ⟨6,8,(digits "021202021212121"),[digits "121200"]⟩,
  ⟨5,6,(digits "202022212000020"),[digits "122000",digits "12201"]⟩,
  ⟨3,3,(digits "221022121212121"),[digits "020202"]⟩,
  ⟨3,3,(digits "221002212122210"),[digits "2012212"]⟩,
  ⟨4,4,(digits "121210212020222"),[digits "12122202"]⟩]

theorem part3_ok : valid (digits "121210212020222") [digits "12122202"]
    part3 ((front false).bits >>> 254) 201 (digits "002022102020202") [digits "12222012"]=true := by
  decide +kernel

def part4 : Route := [
  ⟨5,6,(digits "212020212121210"),[digits "2220212"]⟩,
  ⟨4,3,(digits "221212122121022"),[digits "21212120"]⟩,
  ⟨3,3,(digits "120222121222212"),[digits "021212212"]⟩,
  ⟨3,3,(digits "121002212120222"),[digits "1202000202"]⟩,
  ⟨3,6,(digits "022102210221200"),[digits "20200202"]⟩,
  ⟨4,3,(digits "200212002021221"),[digits "2020202020"]⟩,
  ⟨4,5,(digits "200022102210221"),[digits "212122120"]⟩,
  ⟨3,5,(digits "102210222102122"),[digits "21200212"]⟩,
  ⟨4,4,(digits "202210020202020"),[digits "12212002"]⟩,
  ⟨2,2,pulse,[digits "021212121202",digits "02121212121"]⟩,
  ⟨3,5,(digits "121210212020002"),[digits "2120021221",digits "21200212222"]⟩,
  ⟨5,4,(digits "212020212121210"),[digits "02000202002",digits "0200020201"]⟩,
  ⟨5,5,(digits "212121212020021"),[digits "2001212120"]⟩,
  ⟨2,2,(digits "120222121222212"),[digits "121200212200",digits "121200212201",digits "1212002122020"]⟩,
  ⟨2,4,(digits "212002021221200"),[digits "020212121200",digits "02021212121"]⟩]

theorem part4_ok : valid (digits "212002021221200") [digits "020212121200",digits "02021212121"]
    part4 ((front false).bits >>> 337) 264 (digits "121210212020222") [digits "12122202"]=true := by
  decide +kernel

def part5 : Route := [
  ⟨2,5,(digits "021212121212020"),[digits "2012201220"]⟩,
  ⟨5,3,(digits "210222102122102"),[digits "02122120002"]⟩,
  ⟨6,7,(digits "100021221200212"),[digits "020212002"]⟩,
  ⟨5,6,(digits "210212020002121"),[digits "21212200"]⟩,
  ⟨4,4,(digits "121222212120222"),[digits "12212002"]⟩,
  ⟨1,2,(digits "122102210222102"),[digits "121212120"]⟩,
  ⟨4,5,(digits "020202210020202"),[digits "021202020"]⟩,
  ⟨4,3,(digits "102122102210222"),[digits "0212122120"]⟩,
  ⟨4,4,(digits "202020202210020"),[digits "12221212121",digits "122212121222"]⟩,
  ⟨3,4,(digits "200202210202020"),[digits "202120121202",digits "20212012121"]⟩,
  ⟨3,4,(digits "022221212122121"),[digits "120202020202"]⟩,
  ⟨4,5,(digits "121210212020212"),[digits "02020202002"]⟩,
  ⟨3,4,(digits "212020002121210"),[digits "2121212122121",digits "212121212220"]⟩,
  ⟨6,7,(digits "202020200202210"),[digits "012202001",digits "0122020020"]⟩,
  ⟨3,4,(digits "122121022221212"),[digits "0202122202",digits "0202122220"]⟩]

theorem part5_ok : valid (digits "122121022221212") [digits "0202122202",digits "0202122220"]
    part5 ((front false).bits >>> 419) 324 (digits "212002021221200") [digits "020212121200",digits "02021212121"]=true := by
  decide +kernel

def part6 : Route := [
  ⟨4,3,pulse,[digits "0212122201",digits "02121222020"]⟩]

theorem part6_ok : valid pulse [digits "0212122201",digits "02121222020"]
    part6 ((front false).bits >>> 506) 391 (digits "122121022221212") [digits "0202122202",digits "0202122220"]=true := by
  decide +kernel

theorem verified : (front false).Sends 10 (marks .c) (delay (exchange false .c)) (middle (exchange false .c)) := by
  refine ⟨part0++(part1++(part2++(part3++(part4++(part5++(part6)))))),?_,rfl,rfl⟩
  exact join part0_ok (join part1_ok (join part2_ok (join part3_ok (join part4_ok (join part5_ok (part6_ok))))))

end LowC

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Quartet.Positive
