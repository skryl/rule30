import Rule30.BobbinRelayRailTwinPace

/-! Forward certificate for gain 34. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Pace
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 250000000
set_option maxRecDepth 16000

namespace Low

def strip0 : Forward.Track := [
  ⟨1,2,(digits "021221200212002"),(digits "212222012212")⟩,
  ⟨7,5,(digits "212020212121210"),(digits "020021221212")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "202002020202")⟩,
  ⟨7,8,(digits "210212020212121"),(digits "00212212012")⟩,
  ⟨1,3,(digits "212002021221200"),(digits "0202122212")⟩,
  ⟨7,5,(digits "121210212020212"),(digits "021221212121")⟩,
  ⟨1,3,(digits "200212002021221"),(digits "20212212002")⟩,
  ⟨7,6,(digits "212121210212020"),(digits "020020201220")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "121222020212")⟩,
  ⟨7,6,pulse,(digits "121220121212")⟩,
  ⟨5,6,(digits "121210212020212"),(digits "2021212212")⟩,
  ⟨5,4,(digits "212020212121210"),(digits "0200121212")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "2020122012")⟩,
  ⟨7,8,(digits "210212020212121"),(digits "000202020")⟩,
  ⟨1,3,(digits "212002021221200"),(digits "12122202")⟩,
  ⟨7,5,(digits "121210212020212"),(digits "02021201212")⟩]

theorem strip0_ok : Forward.inspect (digits "121210212020212") (digits "02021201212")
    strip0 (bits >>> 0) 0 pulse (digits "021200212212")=true := by
  decide +kernel

def strip1 : Forward.Track := [
  ⟨1,3,(digits "200212002021221"),(digits "200212002")⟩,
  ⟨7,8,(digits "212121210212020"),(digits "22201220")⟩,
  ⟨5,6,(digits "210212020212121"),(digits "21200212")⟩,
  ⟨5,4,pulse,(digits "020002020")⟩,
  ⟨1,2,(digits "021221200212002"),(digits "121212020")⟩,
  ⟨7,6,(digits "212020212121210"),(digits "1212220212")⟩,
  ⟨1,3,(digits "002021221200212"),(digits "0202121212")⟩,
  ⟨25,19,(digits "120202121212102"),(digits "22201220")⟩,
  ⟨5,6,(digits "121212102120202"),(digits "21200212")⟩,
  ⟨5,4,(digits "102120202121212"),(digits "020002020")⟩,
  ⟨5,5,(digits "202121212102120"),(digits "012121212")⟩,
  ⟨1,2,(digits "212212002120020"),(digits "202020202")⟩,
  ⟨7,5,(digits "120202121212102"),(digits "0202122120")⟩,
  ⟨1,2,(digits "020212212002120"),(digits "20212201212")⟩,
  ⟨7,8,(digits "102120202121212"),(digits "00212212")⟩,
  ⟨1,3,(digits "120020212212002"),(digits "0202122")⟩]

theorem strip1_ok : Forward.inspect (digits "120020212212002") (digits "0202122")
    strip1 (bits >>> 98) 70 (digits "121210212020212") (digits "02021201212")=true := by
  decide +kernel

def strip2 : Forward.Track := [
  ⟨7,5,(digits "212102120202121"),(digits "021221212")⟩,
  ⟨5,5,(digits "120202121212102"),(digits "122020212")⟩,
  ⟨1,3,(digits "020212212002120"),(digits "202121212")⟩,
  ⟨7,6,(digits "102120202121212"),(digits "0212002122")⟩,
  ⟨1,2,(digits "120020212212002"),(digits "2122220122")⟩,
  ⟨25,17,(digits "021202021212121"),(digits "1220202122")⟩,
  ⟨1,3,(digits "200202122120021"),(digits "202121212")⟩,
  ⟨7,6,(digits "121021202021212"),(digits "0212002122")⟩,
  ⟨1,2,(digits "021200202122120"),(digits "2122220122")⟩,
  ⟨7,5,(digits "212121021202021"),(digits "020021221212")⟩,
  ⟨1,2,(digits "120021200202122"),(digits "202002020202")⟩,
  ⟨7,8,(digits "021212121021202"),(digits "00212212012")⟩,
  ⟨1,3,(digits "122120021200202"),(digits "0202122212")⟩,
  ⟨7,5,(digits "202021212121021"),(digits "021221212121")⟩,
  ⟨5,5,(digits "212121021202021"),(digits "122020212012")⟩,
  ⟨1,3,(digits "120021200202122"),(digits "20212121220")⟩]

theorem strip2_ok : Forward.inspect (digits "120021200202122") (digits "20212121220")
    strip2 (bits >>> 214) 156 (digits "120020212212002") (digits "0202122")=true := by
  decide +kernel

def strip3 : Forward.Track := [
  ⟨7,6,(digits "021212121021202"),(digits "021200212212")⟩,
  ⟨1,2,(digits "122120021200202"),(digits "212222012212")⟩,
  ⟨25,17,(digits "212121210212020"),(digits "122020212221")⟩,
  ⟨1,3,(digits "221200212002021"),(digits "202121212121")⟩,
  ⟨25,20,(digits "121212102120202"),(digits "0202020202")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "2021212220")⟩,
  ⟨7,8,(digits "202121212102120"),(digits "002021212")⟩,
  ⟨5,10,(digits "212102120202121"),(digits "12121212")⟩,
  ⟨5,6,(digits "120202121212102"),(digits "2020212")⟩,
  ⟨5,4,(digits "121212102120202"),(digits "02002122")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "20200202")⟩,
  ⟨7,8,(digits "202121212102120"),(digits "00212212")⟩,
  ⟨1,3,(digits "212212002120020"),(digits "0202122")⟩,
  ⟨7,5,(digits "120202121212102"),(digits "021221212")⟩,
  ⟨5,5,(digits "121212102120202"),(digits "122020212")⟩,
  ⟨5,6,(digits "102120202121212"),(digits "21212212")⟩]

theorem strip3_ok : Forward.inspect (digits "102120202121212") (digits "21212212")
    strip3 (bits >>> 330) 236 (digits "120021200202122") (digits "20212121220")=true := by
  decide +kernel

def strip4 : Forward.Track := [
  ⟨5,4,(digits "202121212102120"),(digits "0200202020")⟩,
  ⟨5,5,(digits "212102120202121"),(digits "012120002")⟩,
  ⟨1,2,(digits "002120020212212"),(digits "202020200")⟩,
  ⟨7,5,(digits "121212102120202"),(digits "0202122120")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "20212201212")⟩,
  ⟨25,19,(digits "212121021202021"),(digits "012200021")⟩,
  ⟨5,3,(digits "021202021212121"),(digits "120121212122")⟩,
  ⟨5,6,(digits "021212121021202"),(digits "20121221212")⟩,
  ⟨5,4,(digits "121021202021212"),(digits "020202120121")⟩,
  ⟨1,2,(digits "021200202122120"),(digits "202121212201")⟩,
  ⟨7,8,(digits "212121021202021"),(digits "0020212002")⟩,
  ⟨1,3,(digits "120021200202122"),(digits "0200212020")⟩,
  ⟨25,20,(digits "121210212020212"),(digits "0020202")⟩,
  ⟨5,3,(digits "212020212121210"),(digits "1202000202")⟩,
  ⟨5,6,(digits "212121210212020"),(digits "20122120")⟩,
  ⟨5,4,(digits "210212020212121"),(digits "020212202")⟩]

theorem strip4_ok : Forward.inspect (digits "210212020212121") (digits "020212202")
    strip4 (bits >>> 470) 343 (digits "102120202121212") (digits "21212212")=true := by
  decide +kernel

def strip5 : Forward.Track := [
  ⟨1,2,(digits "212002021221200"),(digits "2021220212")⟩,
  ⟨7,8,(digits "121210212020212"),(digits "002122120")⟩,
  ⟨1,3,(digits "200212002021221"),(digits "02021222")⟩,
  ⟨7,5,(digits "212121210212020"),(digits "021221212")⟩,
  ⟨5,5,(digits "210212020212121"),(digits "122020212")⟩,
  ⟨1,3,(digits "212002021221200"),(digits "202121212")⟩,
  ⟨7,6,(digits "121210212020212"),(digits "0212002122")⟩,
  ⟨1,2,(digits "200212002021221"),(digits "2122220122")⟩,
  ⟨7,5,(digits "212121210212020"),(digits "020021221212")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "202002020202")⟩,
  ⟨7,8,pulse,(digits "00212212012")⟩,
  ⟨1,3,(digits "021221200212002"),(digits "0202122212")⟩,
  ⟨7,5,(digits "212020212121210"),(digits "021221212121")⟩,
  ⟨5,5,(digits "212121210212020"),(digits "122020212012")⟩,
  ⟨1,3,(digits "221200212002021"),(digits "20212121220")⟩,
  ⟨7,6,pulse,(digits "021200212212")⟩]

theorem strip5_ok : Forward.inspect pulse (digits "021200212212")
    strip5 (bits >>> 610) 439 (digits "210212020212121") (digits "020212202")=true := by
  decide +kernel

def route : Forward.Track := (strip0++(strip1++(strip2++(strip3++(strip4++strip5)))))

theorem checked : Forward.inspect pulse (marker false) route bits 0 pulse (marker false)=true :=
  (Forward.join strip0_ok
    (Forward.join strip1_ok
    (Forward.join strip2_ok
    (Forward.join strip3_ok
    (Forward.join strip4_ok
    strip5_ok)))))

theorem active {x : Tape} {n i : Nat} (hn : 2≤n)
    (h : Ready x n pulse (15*i) (marker false)) (w : Window x n 708 record) :
    Ready x (n+708) pulse (15*(i+34)) (marker false) :=
  Pace.run hn checked rfl rfl h w

end Low

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Pace
