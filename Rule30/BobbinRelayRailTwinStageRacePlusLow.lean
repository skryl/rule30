import Rule30.BobbinRelayRailTwinStageRace

/-! Forward certificate for gain 34. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 250000000
set_option maxRecDepth 16000

namespace PlusLow

def strip0 : Forward.Track := [
  ⟨5,3,(digits "121210212020212"),(digits "12012121212")⟩,
  ⟨5,6,(digits "212020212121210"),(digits "20121221212")⟩,
  ⟨5,4,(digits "212121210212020"),(digits "020202120121")⟩,
  ⟨5,8,(digits "210212020212121"),(digits "1212120202")⟩,
  ⟨1,3,(digits "212002021221200"),(digits "0212220212")⟩,
  ⟨7,7,(digits "121210212020212"),(digits "0200121212")⟩,
  ⟨1,2,(digits "200212002021221"),(digits "2020122012")⟩,
  ⟨7,8,(digits "212121210212020"),(digits "000202020")⟩,
  ⟨1,3,(digits "221200212002021"),(digits "12122202")⟩,
  ⟨7,5,pulse,(digits "02021201212")⟩,
  ⟨5,5,(digits "121210212020212"),(digits "12121212202")⟩,
  ⟨5,6,(digits "212020212121210"),(digits "2220122012")⟩,
  ⟨5,6,(digits "212121210212020"),(digits "21200212")⟩,
  ⟨5,4,(digits "210212020212121"),(digits "020002020")⟩,
  ⟨1,2,(digits "212002021221200"),(digits "121212020")⟩,
  ⟨7,6,(digits "121210212020212"),(digits "1212220212")⟩]

theorem strip0_ok : Forward.inspect (digits "121210212020212") (digits "1212220212")
    strip0 (plusBits >>> 0) 0 pulse (digits "012200212")=true := by
  decide +kernel

def strip1 : Forward.Track := [
  ⟨1,3,(digits "200212002021221"),(digits "0202121212")⟩,
  ⟨25,19,(digits "212102120202121"),(digits "22201220")⟩,
  ⟨1,1,(digits "002120020212212"),(digits "020201222")⟩,
  ⟨7,6,(digits "121212102120202"),(digits "121212121212")⟩,
  ⟨1,1,(digits "212002120020212"),(digits "122120021221")⟩,
  ⟨25,20,(digits "212121021202021"),(digits "1222021212")⟩,
  ⟨1,3,(digits "120021200202122"),(digits "200122012")⟩,
  ⟨7,6,(digits "021212121021202"),(digits "0121202020")⟩,
  ⟨1,2,(digits "122120021200202"),(digits "20202001212")⟩,
  ⟨7,5,(digits "202021212121021"),(digits "020212222012")⟩,
  ⟨1,2,(digits "202122120021200"),(digits "202122012121")⟩,
  ⟨7,8,(digits "021202021212121"),(digits "00212212122")⟩,
  ⟨1,3,(digits "200202122120021"),(digits "02021221212")⟩,
  ⟨7,5,(digits "121021202021212"),(digits "021221212020")⟩,
  ⟨5,5,(digits "202021212121021"),(digits "12202021212")⟩,
  ⟨1,3,(digits "202122120021200"),(digits "20212121212")⟩]

theorem strip1_ok : Forward.inspect (digits "202122120021200") (digits "20212121212")
    strip1 (plusBits >>> 104) 78 (digits "121210212020212") (digits "1212220212")=true := by
  decide +kernel

def strip2 : Forward.Track := [
  ⟨7,6,(digits "021202021212121"),(digits "0212002122")⟩,
  ⟨1,2,(digits "200202122120021"),(digits "2122220122")⟩,
  ⟨25,17,(digits "212020212121210"),(digits "1220202122")⟩,
  ⟨1,3,(digits "002021221200212"),(digits "202121212")⟩,
  ⟨7,6,(digits "210212020212121"),(digits "0212002122")⟩,
  ⟨1,2,(digits "212002021221200"),(digits "2122220122")⟩,
  ⟨7,5,(digits "121210212020212"),(digits "020021221212")⟩,
  ⟨1,2,(digits "200212002021221"),(digits "202002020202")⟩,
  ⟨7,8,(digits "212121210212020"),(digits "00212212012")⟩,
  ⟨1,3,(digits "221200212002021"),(digits "0202122212")⟩,
  ⟨7,5,pulse,(digits "021221212121")⟩,
  ⟨5,5,(digits "121210212020212"),(digits "122020212012")⟩,
  ⟨1,3,(digits "200212002021221"),(digits "20212121220")⟩,
  ⟨7,6,(digits "212121210212020"),(digits "021200212212")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "212222012212")⟩,
  ⟨25,17,(digits "121212102120202"),(digits "122020212221")⟩]

theorem strip2_ok : Forward.inspect (digits "121212102120202") (digits "122020212221")
    strip2 (plusBits >>> 234) 170 (digits "202122120021200") (digits "20212121212")=true := by
  decide +kernel

def strip3 : Forward.Track := [
  ⟨1,3,(digits "212002120020212"),(digits "202121212121")⟩,
  ⟨25,20,(digits "212121021202021"),(digits "0202020202")⟩,
  ⟨1,2,(digits "120021200202122"),(digits "2021212220")⟩,
  ⟨7,8,(digits "021212121021202"),(digits "002021212")⟩,
  ⟨5,10,(digits "121021202021212"),(digits "12121212")⟩,
  ⟨5,6,(digits "202021212121021"),(digits "2020212")⟩,
  ⟨5,4,(digits "212121021202021"),(digits "02002122")⟩,
  ⟨1,2,(digits "120021200202122"),(digits "20200202")⟩,
  ⟨7,8,(digits "021212121021202"),(digits "00212212")⟩,
  ⟨1,3,(digits "122120021200202"),(digits "0202122")⟩,
  ⟨7,5,(digits "202021212121021"),(digits "021221212")⟩,
  ⟨5,5,(digits "212121021202021"),(digits "122020212")⟩,
  ⟨1,3,(digits "120021200202122"),(digits "202121212")⟩,
  ⟨7,6,(digits "021212121021202"),(digits "0212002122")⟩,
  ⟨1,2,(digits "122120021200202"),(digits "2122220122")⟩,
  ⟨25,17,(digits "212121210212020"),(digits "1220202122")⟩]

theorem strip3_ok : Forward.inspect (digits "212121210212020") (digits "1220202122")
    strip3 (plusBits >>> 370) 262 (digits "121212102120202") (digits "122020212221")=true := by
  decide +kernel

def strip4 : Forward.Track := [
  ⟨5,6,(digits "210212020212121"),(digits "2121221212")⟩,
  ⟨1,1,(digits "212002021221200"),(digits "02020212212")⟩,
  ⟨7,6,(digits "121210212020212"),(digits "12121200012")⟩,
  ⟨1,1,(digits "200212002021221"),(digits "12212000002")⟩,
  ⟨7,8,(digits "212121210212020"),(digits "0200121212")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "2020122012")⟩,
  ⟨7,8,pulse,(digits "000202020")⟩,
  ⟨1,3,(digits "021221200212002"),(digits "12122202")⟩,
  ⟨7,5,(digits "212020212121210"),(digits "02021201212")⟩,
  ⟨5,5,(digits "212121210212020"),(digits "12121212202")⟩,
  ⟨5,6,(digits "210212020212121"),(digits "2220122012")⟩,
  ⟨1,1,(digits "212002021221200"),(digits "02020122212")⟩,
  ⟨7,6,(digits "121210212020212"),(digits "121212121212")⟩,
  ⟨1,1,(digits "200212002021221"),(digits "122120021221")⟩,
  ⟨7,8,(digits "212121210212020"),(digits "020012202121")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "202012220122")⟩]

theorem strip4_ok : Forward.inspect (digits "221200212002021") (digits "202012220122")
    strip4 (plusBits >>> 506) 366 (digits "212121210212020") (digits "1220202122")=true := by
  decide +kernel

def strip5 : Forward.Track := [
  ⟨25,19,(digits "121212102120202"),(digits "0122002122")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "202120202")⟩,
  ⟨7,5,(digits "202121212102120"),(digits "02021212202")⟩,
  ⟨1,2,(digits "212212002120020"),(digits "20212212122")⟩,
  ⟨25,19,(digits "021212121021202"),(digits "012201212")⟩,
  ⟨1,2,(digits "122120021200202"),(digits "20212002")⟩,
  ⟨7,5,(digits "202021212121021"),(digits "02021200212")⟩,
  ⟨1,2,(digits "202122120021200"),(digits "20212222012")⟩,
  ⟨25,19,pulse,(digits "012200212")⟩]

theorem strip5_ok : Forward.inspect pulse (digits "012200212")
    strip5 (plusBits >>> 602) 435 (digits "221200212002021") (digits "202012220122")=true := by
  decide +kernel

def route : Forward.Track := (strip0++(strip1++(strip2++(strip3++(strip4++strip5)))))

theorem checked : Forward.inspect pulse (Turn.lead false) route plusBits 0 pulse (Turn.lead false)=true :=
  (Forward.join strip0_ok
    (Forward.join strip1_ok
    (Forward.join strip2_ok
    (Forward.join strip3_ok
    (Forward.join strip4_ok
    strip5_ok)))))

theorem active {x : Tape} {n i : Nat} (hn : 2≤n)
    (h : Primed x n pulse (15*i) (Turn.lead false)) (w : Window x n 713 plus) :
    Primed x (n+713) pulse (15*(i+34)) (Turn.lead false) :=
  Turn.advance hn checked rfl rfl h w

end PlusLow

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race
