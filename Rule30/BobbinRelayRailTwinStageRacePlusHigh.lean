import Rule30.BobbinRelayRailTwinStageRace

/-! Forward certificate for gain 33. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 250000000
set_option maxRecDepth 16000

namespace PlusHigh

def strip0 : Forward.Track := [
  ⟨5,3,(digits "121210212020212"),(digits "120121221212")⟩,
  ⟨5,6,(digits "212020212121210"),(digits "2012122012")⟩,
  ⟨5,4,(digits "212121210212020"),(digits "020202120202")⟩,
  ⟨5,8,(digits "210212020212121"),(digits "1212121212")⟩,
  ⟨1,3,(digits "212002021221200"),(digits "02122120")⟩,
  ⟨7,7,(digits "121210212020212"),(digits "02002122")⟩,
  ⟨1,2,(digits "200212002021221"),(digits "20200202")⟩,
  ⟨7,8,(digits "212121210212020"),(digits "00212212")⟩,
  ⟨1,3,(digits "221200212002021"),(digits "0202122")⟩,
  ⟨7,5,pulse,(digits "021221212")⟩,
  ⟨5,5,(digits "121210212020212"),(digits "122020212")⟩,
  ⟨5,6,(digits "212020212121210"),(digits "21212212")⟩,
  ⟨5,4,(digits "212121210212020"),(digits "0200202020")⟩,
  ⟨5,5,(digits "210212020212121"),(digits "012120002")⟩,
  ⟨1,2,(digits "212002021221200"),(digits "202020200")⟩,
  ⟨7,5,(digits "121210212020212"),(digits "0202122120")⟩]

theorem strip0_ok : Forward.inspect (digits "121210212020212") (digits "0202122120")
    strip0 (plusBits >>> 0) 0 pulse (digits "012201212")=true := by
  decide +kernel

def strip1 : Forward.Track := [
  ⟨1,2,(digits "200212002021221"),(digits "20212201212")⟩,
  ⟨25,19,(digits "212102120202121"),(digits "012200021")⟩,
  ⟨1,2,(digits "002120020212212"),(digits "20212121212")⟩,
  ⟨7,5,(digits "121212102120202"),(digits "02021200202")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "202122220212")⟩,
  ⟨25,19,(digits "212121021202021"),(digits "012201212")⟩,
  ⟨1,2,(digits "120021200202122"),(digits "20212002")⟩,
  ⟨7,5,(digits "021212121021202"),(digits "02021200212")⟩,
  ⟨1,2,(digits "122120021200202"),(digits "20212222012")⟩,
  ⟨7,8,(digits "202021212121021"),(digits "002020202")⟩,
  ⟨1,3,(digits "202122120021200"),(digits "02001212")⟩,
  ⟨7,5,(digits "021202021212121"),(digits "0212121212")⟩,
  ⟨1,3,(digits "200202122120021"),(digits "202020202")⟩,
  ⟨7,6,(digits "121021202021212"),(digits "020002020")⟩,
  ⟨5,5,(digits "202021212121021"),(digits "012121212")⟩,
  ⟨1,2,(digits "202122120021200"),(digits "202020202")⟩]

theorem strip1_ok : Forward.inspect (digits "202122120021200") (digits "202020202")
    strip1 (plusBits >>> 104) 76 (digits "121210212020212") (digits "0202122120")=true := by
  decide +kernel

def strip2 : Forward.Track := [
  ⟨7,5,(digits "021202021212121"),(digits "0202122120")⟩,
  ⟨1,2,(digits "200202122120021"),(digits "20212201212")⟩,
  ⟨25,19,(digits "212020212121210"),(digits "012200021")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "20212121212")⟩,
  ⟨7,5,(digits "210212020212121"),(digits "02021200202")⟩,
  ⟨1,2,(digits "212002021221200"),(digits "202122220212")⟩,
  ⟨7,8,(digits "121210212020212"),(digits "00202020212")⟩,
  ⟨1,3,(digits "200212002021221"),(digits "020012120")⟩,
  ⟨7,5,(digits "212121210212020"),(digits "021212121212")⟩,
  ⟨1,3,(digits "221200212002021"),(digits "20202020202")⟩,
  ⟨7,6,pulse,(digits "020002020021")⟩,
  ⟨5,5,(digits "121210212020212"),(digits "012121212000")⟩,
  ⟨1,2,(digits "200212002021221"),(digits "202020202020")⟩,
  ⟨7,5,(digits "212121210212020"),(digits "020212212020")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "20212201212")⟩,
  ⟨25,19,(digits "121212102120202"),(digits "012200021")⟩]

theorem strip2_ok : Forward.inspect (digits "121212102120202") (digits "012200021")
    strip2 (plusBits >>> 234) 166 (digits "202122120021200") (digits "202020202")=true := by
  decide +kernel

def strip3 : Forward.Track := [
  ⟨1,2,(digits "212002120020212"),(digits "20212121212")⟩,
  ⟨25,17,(digits "212121021202021"),(digits "12121200012")⟩,
  ⟨1,3,(digits "120021200202122"),(digits "212000002")⟩,
  ⟨7,6,(digits "021212121021202"),(digits "0121202020")⟩,
  ⟨5,3,(digits "121021202021212"),(digits "120021220212")⟩,
  ⟨5,6,(digits "202021212121021"),(digits "20212202122")⟩,
  ⟨5,4,(digits "212121021202021"),(digits "0200121212")⟩,
  ⟨1,2,(digits "120021200202122"),(digits "2020122012")⟩,
  ⟨7,8,(digits "021212121021202"),(digits "000202020")⟩,
  ⟨1,3,(digits "122120021200202"),(digits "12122202")⟩,
  ⟨7,5,(digits "202021212121021"),(digits "02021201212")⟩,
  ⟨5,5,(digits "212121021202021"),(digits "12121212202")⟩,
  ⟨1,3,(digits "120021200202122"),(digits "2120020200")⟩,
  ⟨7,6,(digits "021212121021202"),(digits "012120200")⟩,
  ⟨1,2,(digits "122120021200202"),(digits "20202000")⟩,
  ⟨25,17,(digits "212121210212020"),(digits "12122202")⟩]

theorem strip3_ok : Forward.inspect (digits "212121210212020") (digits "12122202")
    strip3 (plusBits >>> 370) 259 (digits "121212102120202") (digits "012200021")=true := by
  decide +kernel

def strip4 : Forward.Track := [
  ⟨5,6,(digits "210212020212121"),(digits "2220212")⟩,
  ⟨1,1,(digits "212002021221200"),(digits "0202002")⟩,
  ⟨7,6,(digits "121210212020212"),(digits "121212020")⟩,
  ⟨1,1,(digits "200212002021221"),(digits "12212001212")⟩,
  ⟨7,8,(digits "212121210212020"),(digits "020001212")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "202020202")⟩,
  ⟨7,8,pulse,(digits "00202020")⟩,
  ⟨1,3,(digits "021221200212002"),(digits "02001212")⟩,
  ⟨7,5,(digits "212020212121210"),(digits "0212121212")⟩,
  ⟨5,5,(digits "212121210212020"),(digits "122120202")⟩,
  ⟨5,6,(digits "210212020212121"),(digits "22020202")⟩,
  ⟨1,1,(digits "212002021221200"),(digits "021212220")⟩,
  ⟨7,6,(digits "121210212020212"),(digits "121221212")⟩,
  ⟨1,1,(digits "200212002021221"),(digits "12212121212")⟩,
  ⟨7,8,(digits "212121210212020"),(digits "0202121222")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "2021221212")⟩]

theorem strip4_ok : Forward.inspect (digits "221200212002021") (digits "2021221212")
    strip4 (plusBits >>> 506) 351 (digits "212121210212020") (digits "12122202")=true := by
  decide +kernel

def strip5 : Forward.Track := [
  ⟨25,19,(digits "121212102120202"),(digits "01220121")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "20212002")⟩,
  ⟨7,5,(digits "202121212102120"),(digits "02021200212")⟩,
  ⟨1,2,(digits "212212002120020"),(digits "20212222012")⟩,
  ⟨25,19,(digits "021212121021202"),(digits "012200212")⟩,
  ⟨1,2,(digits "122120021200202"),(digits "202120202")⟩,
  ⟨7,5,(digits "202021212121021"),(digits "02021212202")⟩,
  ⟨1,2,(digits "202122120021200"),(digits "20212212122")⟩,
  ⟨25,19,pulse,(digits "012201212")⟩]

theorem strip5_ok : Forward.inspect pulse (digits "012201212")
    strip5 (plusBits >>> 602) 420 (digits "221200212002021") (digits "2021221212")=true := by
  decide +kernel

def route : Forward.Track := (strip0++(strip1++(strip2++(strip3++(strip4++strip5)))))

theorem checked : Forward.inspect pulse (Turn.lead true) route plusBits 0 pulse (Turn.lead true)=true :=
  (Forward.join strip0_ok
    (Forward.join strip1_ok
    (Forward.join strip2_ok
    (Forward.join strip3_ok
    (Forward.join strip4_ok
    strip5_ok)))))

theorem active {x : Tape} {n i : Nat} (hn : 2≤n)
    (h : Primed x n pulse (15*i) (Turn.lead true)) (w : Window x n 713 plus) :
    Primed x (n+713) pulse (15*(i+33)) (Turn.lead true) :=
  Turn.advance hn checked rfl rfl h w

end PlusHigh

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race
