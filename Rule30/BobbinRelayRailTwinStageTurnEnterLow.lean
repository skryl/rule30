import Rule30.BobbinRelayRailTwinStageTurn

/-! Front trajectory with gain 57 and a retained speed marker. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 250000000
set_option maxRecDepth 16000

namespace EnterLow

def strip0 : Forward.Track := [
  ⟨1,2,(digits "021221200212002"),(digits "20202000")⟩,
  ⟨25,17,(digits "202121212102120"),(digits "12122202")⟩,
  ⟨1,3,(digits "212212002120020"),(digits "21212020")⟩,
  ⟨7,6,(digits "120202121212102"),(digits "012120200")⟩,
  ⟨1,2,(digits "020212212002120"),(digits "20202000")⟩,
  ⟨25,17,(digits "202021212121021"),(digits "12122202")⟩,
  ⟨1,3,(digits "202122120021200"),(digits "21212020")⟩,
  ⟨7,6,(digits "021202021212121"),(digits "012120200")⟩,
  ⟨1,2,(digits "200202122120021"),(digits "20202000")⟩,
  ⟨25,17,(digits "212020212121210"),(digits "12122202")⟩,
  ⟨1,3,(digits "002021221200212"),(digits "21212020")⟩,
  ⟨7,6,(digits "210212020212121"),(digits "012120200")⟩,
  ⟨1,2,(digits "212002021221200"),(digits "20202000")⟩,
  ⟨25,17,(digits "102120202121212"),(digits "12122202")⟩,
  ⟨1,3,(digits "120020212212002"),(digits "21212020")⟩,
  ⟨7,6,(digits "212102120202121"),(digits "012120200")⟩]

theorem strip0_ok : Forward.inspect (digits "212102120202121") (digits "012120200")
    strip0 (enterBits >>> 0) 0 pulse (digits "012120200")=true := by
  decide +kernel

def strip1 : Forward.Track := [
  ⟨1,2,(digits "002120020212212"),(digits "20202000")⟩,
  ⟨25,17,(digits "121021202021212"),(digits "12122202")⟩,
  ⟨1,3,(digits "021200202122120"),(digits "21212020")⟩,
  ⟨7,6,(digits "212121021202021"),(digits "012120200")⟩,
  ⟨1,2,(digits "120021200202122"),(digits "20202000")⟩,
  ⟨25,17,(digits "121210212020212"),(digits "12122202")⟩,
  ⟨1,3,(digits "200212002021221"),(digits "21212020")⟩,
  ⟨7,6,(digits "212121210212020"),(digits "012120200")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "20202000")⟩,
  ⟨25,17,(digits "121212102120202"),(digits "12122202")⟩,
  ⟨5,6,(digits "102120202121212"),(digits "2220212")⟩,
  ⟨5,6,(digits "202121212102120"),(digits "2121212")⟩,
  ⟨5,4,(digits "212102120202121"),(digits "02002122")⟩,
  ⟨1,2,(digits "002120020212212"),(digits "121221212")⟩,
  ⟨7,6,(digits "121212102120202"),(digits "1212201220")⟩,
  ⟨1,3,(digits "212002120020212"),(digits "020201222")⟩]

theorem strip1_ok : Forward.inspect (digits "212002120020212") (digits "020201222")
    strip1 (enterBits >>> 168) 112 (digits "212102120202121") (digits "012120200")=true := by
  decide +kernel

def strip2 : Forward.Track := [
  ⟨25,19,(digits "212121021202021"),(digits "2220122")⟩,
  ⟨5,6,(digits "021202021212121"),(digits "212002")⟩,
  ⟨5,4,(digits "021212121021202"),(digits "02000202")⟩,
  ⟨5,5,(digits "121021202021212"),(digits "012121212")⟩,
  ⟨1,2,(digits "021200202122120"),(digits "202020202")⟩,
  ⟨7,5,(digits "212121021202021"),(digits "0202122120")⟩,
  ⟨1,2,(digits "120021200202122"),(digits "20212201212")⟩,
  ⟨25,19,(digits "121210212020212"),(digits "012200021")⟩,
  ⟨1,2,(digits "200212002021221"),(digits "20212121212")⟩,
  ⟨25,17,(digits "212102120202121"),(digits "12121200012")⟩,
  ⟨1,3,(digits "002120020212212"),(digits "212000002")⟩,
  ⟨7,6,(digits "121212102120202"),(digits "0121202020")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "20202001212")⟩,
  ⟨25,17,(digits "212121021202021"),(digits "12122202122")⟩,
  ⟨1,3,(digits "120021200202122"),(digits "212120202")⟩,
  ⟨7,6,(digits "021212121021202"),(digits "012120200")⟩]

theorem strip2_ok : Forward.inspect (digits "021212121021202") (digits "012120200")
    strip2 (enterBits >>> 318) 214 (digits "212002120020212") (digits "020201222")=true := by
  decide +kernel

def strip3 : Forward.Track := [
  ⟨1,2,(digits "122120021200202"),(digits "20202000")⟩,
  ⟨25,17,(digits "212121210212020"),(digits "12122202")⟩,
  ⟨1,3,(digits "221200212002021"),(digits "21212020")⟩,
  ⟨7,6,pulse,(digits "012120200")⟩,
  ⟨1,2,(digits "021221200212002"),(digits "20202000")⟩,
  ⟨25,17,(digits "202121212102120"),(digits "12122202")⟩,
  ⟨1,3,(digits "212212002120020"),(digits "21212020")⟩,
  ⟨7,6,(digits "120202121212102"),(digits "012120200")⟩,
  ⟨1,2,(digits "020212212002120"),(digits "20202000")⟩,
  ⟨25,17,(digits "202021212121021"),(digits "12122202")⟩,
  ⟨1,3,(digits "202122120021200"),(digits "21212020")⟩,
  ⟨7,6,(digits "021202021212121"),(digits "012120200")⟩,
  ⟨1,2,(digits "200202122120021"),(digits "20202000")⟩,
  ⟨25,17,(digits "212020212121210"),(digits "12122202")⟩,
  ⟨1,3,(digits "002021221200212"),(digits "21212020")⟩,
  ⟨7,6,(digits "210212020212121"),(digits "012120200")⟩]

theorem strip3_ok : Forward.inspect (digits "210212020212121") (digits "012120200")
    strip3 (enterBits >>> 492) 332 (digits "021212121021202") (digits "012120200")=true := by
  decide +kernel

def strip4 : Forward.Track := [
  ⟨1,2,(digits "212002021221200"),(digits "20202000")⟩,
  ⟨25,17,(digits "102120202121212"),(digits "12122202")⟩,
  ⟨1,3,(digits "120020212212002"),(digits "21212020")⟩,
  ⟨7,6,(digits "212102120202121"),(digits "012120200")⟩,
  ⟨1,2,(digits "002120020212212"),(digits "20202000")⟩,
  ⟨25,17,(digits "121021202021212"),(digits "12122202")⟩,
  ⟨1,3,(digits "021200202122120"),(digits "21212020")⟩,
  ⟨7,6,(digits "212121021202021"),(digits "012120200")⟩,
  ⟨1,2,(digits "120021200202122"),(digits "20202000")⟩,
  ⟨25,17,(digits "121210212020212"),(digits "12122202")⟩,
  ⟨1,3,(digits "200212002021221"),(digits "21212020")⟩,
  ⟨7,6,(digits "212121210212020"),(digits "012120200")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "20202000")⟩,
  ⟨25,17,(digits "121212102120202"),(digits "12122202")⟩,
  ⟨5,6,(digits "102120202121212"),(digits "2220212")⟩,
  ⟨1,1,(digits "120020212212002"),(digits "0202002")⟩]

theorem strip4_ok : Forward.inspect (digits "120020212212002") (digits "0202002")
    strip4 (enterBits >>> 660) 444 (digits "210212020212121") (digits "012120200")=true := by
  decide +kernel

def strip5 : Forward.Track := [
  ⟨7,6,(digits "212102120202121"),(digits "121212020")⟩,
  ⟨1,1,(digits "002120020212212"),(digits "12212001212")⟩,
  ⟨7,8,(digits "121212102120202"),(digits "020001212")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "202020202")⟩,
  ⟨7,8,(digits "202121212102120"),(digits "00202020")⟩,
  ⟨1,3,(digits "212212002120020"),(digits "02001212")⟩,
  ⟨7,5,(digits "120202121212102"),(digits "0212121212")⟩,
  ⟨5,5,(digits "121212102120202"),(digits "122120202")⟩,
  ⟨5,6,(digits "102120202121212"),(digits "22020202")⟩,
  ⟨1,1,(digits "120020212212002"),(digits "021212220")⟩,
  ⟨7,6,(digits "212102120202121"),(digits "121221212")⟩,
  ⟨1,1,(digits "002120020212212"),(digits "12212121212")⟩,
  ⟨7,8,(digits "121212102120202"),(digits "0202121222")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "2021221212")⟩,
  ⟨25,19,(digits "212121021202021"),(digits "01220121")⟩,
  ⟨5,3,(digits "021202021212121"),(digits "120121221212")⟩]

theorem strip5_ok : Forward.inspect (digits "021202021212121") (digits "120121221212")
    strip5 (enterBits >>> 826) 554 (digits "120020212212002") (digits "0202002")=true := by
  decide +kernel

def strip6 : Forward.Track := [
  ⟨5,6,(digits "021212121021202"),(digits "2012122012")⟩,
  ⟨5,4,(digits "121021202021212"),(digits "020202120202")⟩,
  ⟨1,2,(digits "021200202122120"),(digits "202121212220")⟩,
  ⟨7,8,(digits "212121021202021"),(digits "00202121212")⟩,
  ⟨1,3,(digits "120021200202122"),(digits "0200212212")⟩,
  ⟨7,5,(digits "021212121021202"),(digits "02121221212")⟩,
  ⟨1,3,(digits "122120021200202"),(digits "2020212212")⟩,
  ⟨7,6,(digits "202021212121021"),(digits "0200002122")⟩,
  ⟨5,5,(digits "212121021202021"),(digits "012120200")⟩,
  ⟨5,3,(digits "021202021212121"),(digits "12002122020")⟩,
  ⟨5,6,(digits "021212121021202"),(digits "2021220212")⟩,
  ⟨1,2,(digits "122120021200202"),(digits "1221212212")⟩,
  ⟨7,8,(digits "202021212121021"),(digits "020202020")⟩,
  ⟨1,2,(digits "202122120021200"),(digits "202121222")⟩,
  ⟨25,19,pulse,(digits "0122001")⟩,
  ⟨1,2,(digits "021221200212002"),(digits "20212122")⟩]

theorem strip6_ok : Forward.inspect (digits "021221200212002") (digits "20212122")
    strip6 (enterBits >>> 946) 638 (digits "021202021212121") (digits "120121221212")=true := by
  decide +kernel

def strip7 : Forward.Track := [
  ⟨7,5,(digits "212020212121210"),(digits "02021201212")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "2021222120")⟩,
  ⟨7,8,(digits "210212020212121"),(digits "002021212")⟩,
  ⟨1,3,(digits "212002021221200"),(digits "02002122")⟩,
  ⟨7,5,(digits "121210212020212"),(digits "021212212")⟩,
  ⟨1,3,(digits "200212002021221"),(digits "20202122")⟩,
  ⟨7,6,(digits "212121210212020"),(digits "0200002")⟩,
  ⟨5,5,(digits "210212020212121"),(digits "01212020")⟩,
  ⟨5,3,pulse,(digits "1200212202")⟩,
  ⟨5,6,(digits "121210212020212"),(digits "2021220212")⟩,
  ⟨1,2,(digits "200212002021221"),(digits "1221212212")⟩,
  ⟨7,8,(digits "212121210212020"),(digits "020202020")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "202121222")⟩,
  ⟨25,19,(digits "121212102120202"),(digits "0122001")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "20212122")⟩,
  ⟨7,5,(digits "202121212102120"),(digits "02021201212")⟩]

theorem strip7_ok : Forward.inspect (digits "202121212102120") (digits "02021201212")
    strip7 (enterBits >>> 1062) 722 (digits "021221200212002") (digits "20212122")=true := by
  decide +kernel

def strip8 : Forward.Track := [
  ⟨1,2,(digits "212212002120020"),(digits "2021222120")⟩,
  ⟨25,19,(digits "021212121021202"),(digits "01220121")⟩,
  ⟨1,2,(digits "122120021200202"),(digits "20212002")⟩,
  ⟨7,5,(digits "202021212121021"),(digits "02021200212")⟩,
  ⟨1,2,(digits "202122120021200"),(digits "20212222012")⟩,
  ⟨25,19,pulse,(digits "012200212")⟩]

theorem strip8_ok : Forward.inspect pulse (digits "012200212")
    strip8 (enterBits >>> 1182) 806 (digits "202121212102120") (digits "02021201212")=true := by
  decide +kernel

def route : Forward.Track := (strip0++(strip1++(strip2++(strip3++(strip4++(strip5++(strip6++(strip7++strip8))))))))

theorem checked : Forward.inspect pulse (lead false) route enterBits 0 pulse (marker false)=true :=
  (Forward.join strip0_ok
    (Forward.join strip1_ok
    (Forward.join strip2_ok
    (Forward.join strip3_ok
    (Forward.join strip4_ok
    (Forward.join strip5_ok
    (Forward.join strip6_ok
    (Forward.join strip7_ok
    strip8_ok))))))))

theorem active {x : Tape} {n i : Nat} (hn : 2≤n)
    (h : Primed x n pulse (15*i) (marker false)) (w : Window x n 1254 enter) :
    Primed x (n+1254) pulse (15*(i+57)) (lead false) :=
  advance hn checked rfl rfl h w

end EnterLow

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn
