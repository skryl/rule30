import Rule30.BobbinRelayRailTwinPace

/-! Forward certificate for gain 33. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Pace
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 250000000
set_option maxRecDepth 16000

namespace High

def strip0 : Forward.Track := [
  ⟨1,2,(digits "021221200212002"),(digits "212221212")⟩,
  ⟨7,5,(digits "212020212121210"),(digits "0200212002")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "20200212020")⟩,
  ⟨7,8,(digits "210212020212121"),(digits "0021221212")⟩,
  ⟨1,3,(digits "212002021221200"),(digits "020212212")⟩,
  ⟨7,5,(digits "121210212020212"),(digits "021221212020")⟩,
  ⟨1,3,(digits "200212002021221"),(digits "20212212020")⟩,
  ⟨7,6,(digits "212121210212020"),(digits "02002020202")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "121222021212")⟩,
  ⟨7,6,pulse,(digits "121220122012")⟩,
  ⟨5,6,(digits "121210212020212"),(digits "202120200121")⟩,
  ⟨5,4,(digits "212020212121210"),(digits "020012201220")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "202012221212")⟩,
  ⟨7,8,(digits "210212020212121"),(digits "0002122120")⟩,
  ⟨1,3,(digits "212002021221200"),(digits "12121200")⟩,
  ⟨7,5,(digits "121210212020212"),(digits "0202020202")⟩]

theorem strip0_ok : Forward.inspect (digits "121210212020212") (digits "0202020202")
    strip0 (bits >>> 0) 0 pulse (digits "021201220")=true := by
  decide +kernel

def strip1 : Forward.Track := [
  ⟨1,3,(digits "200212002021221"),(digits "2001212020")⟩,
  ⟨7,8,(digits "212121210212020"),(digits "212002122")⟩,
  ⟨5,4,(digits "210212020212121"),(digits "020002020")⟩,
  ⟨5,5,pulse,(digits "012121212")⟩,
  ⟨1,2,(digits "021221200212002"),(digits "202020202")⟩,
  ⟨7,5,(digits "212020212121210"),(digits "0202122120")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "20212201212")⟩,
  ⟨25,19,(digits "120202121212102"),(digits "012200021")⟩,
  ⟨5,3,(digits "121212102120202"),(digits "120121212122")⟩,
  ⟨5,6,(digits "102120202121212"),(digits "20121221212")⟩,
  ⟨5,4,(digits "202121212102120"),(digits "020202120121")⟩,
  ⟨1,2,(digits "212212002120020"),(digits "202121212201")⟩,
  ⟨7,8,(digits "120202121212102"),(digits "0020212002")⟩,
  ⟨1,3,(digits "020212212002120"),(digits "0200212020")⟩,
  ⟨7,5,(digits "102120202121212"),(digits "02121222020")⟩,
  ⟨1,3,(digits "120020212212002"),(digits "202020200")⟩]

theorem strip1_ok : Forward.inspect (digits "120020212212002") (digits "202020200")
    strip1 (bits >>> 98) 70 (digits "121210212020212") (digits "0202020202")=true := by
  decide +kernel

def strip2 : Forward.Track := [
  ⟨7,6,(digits "212102120202121"),(digits "020002020")⟩,
  ⟨5,5,(digits "120202121212102"),(digits "012121212")⟩,
  ⟨1,2,(digits "020212212002120"),(digits "202020202")⟩,
  ⟨7,5,(digits "102120202121212"),(digits "0202122120")⟩,
  ⟨1,2,(digits "120020212212002"),(digits "20212201212")⟩,
  ⟨25,19,(digits "021202021212121"),(digits "012200021")⟩,
  ⟨1,2,(digits "200202122120021"),(digits "20212121212")⟩,
  ⟨7,5,(digits "121021202021212"),(digits "02021200202")⟩,
  ⟨1,2,(digits "021200202122120"),(digits "202122220212")⟩,
  ⟨7,8,(digits "212121021202021"),(digits "00202020212")⟩,
  ⟨1,3,(digits "120021200202122"),(digits "020012120")⟩,
  ⟨7,5,(digits "021212121021202"),(digits "021212121212")⟩,
  ⟨1,3,(digits "122120021200202"),(digits "20202020202")⟩,
  ⟨7,6,(digits "202021212121021"),(digits "020002020021")⟩,
  ⟨5,5,(digits "212121021202021"),(digits "012121212000")⟩,
  ⟨1,2,(digits "120021200202122"),(digits "202020202020")⟩]

theorem strip2_ok : Forward.inspect (digits "120021200202122") (digits "202020202020")
    strip2 (bits >>> 214) 152 (digits "120020212212002") (digits "202020200")=true := by
  decide +kernel

def strip3 : Forward.Track := [
  ⟨7,5,(digits "021212121021202"),(digits "020212212020")⟩,
  ⟨1,2,(digits "122120021200202"),(digits "20212201212")⟩,
  ⟨25,19,(digits "212121210212020"),(digits "012200021")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "20212121212")⟩,
  ⟨25,17,(digits "121212102120202"),(digits "12121200012")⟩,
  ⟨1,3,(digits "212002120020212"),(digits "212000002")⟩,
  ⟨7,6,(digits "202121212102120"),(digits "0121202020")⟩,
  ⟨5,3,(digits "212102120202121"),(digits "120021220212")⟩,
  ⟨5,6,(digits "120202121212102"),(digits "20212202122")⟩,
  ⟨5,4,(digits "121212102120202"),(digits "0200121212")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "2020122012")⟩,
  ⟨7,8,(digits "202121212102120"),(digits "000202020")⟩,
  ⟨1,3,(digits "212212002120020"),(digits "12122202")⟩,
  ⟨7,5,(digits "120202121212102"),(digits "02021201212")⟩,
  ⟨5,5,(digits "121212102120202"),(digits "12121212202")⟩,
  ⟨5,6,(digits "102120202121212"),(digits "2220122012")⟩]

theorem strip3_ok : Forward.inspect (digits "102120202121212") (digits "2220122012")
    strip3 (bits >>> 330) 232 (digits "120021200202122") (digits "202020202020")=true := by
  decide +kernel

def strip4 : Forward.Track := [
  ⟨5,6,(digits "202121212102120"),(digits "21200212")⟩,
  ⟨5,4,(digits "212102120202121"),(digits "020002020")⟩,
  ⟨1,2,(digits "002120020212212"),(digits "121212020")⟩,
  ⟨7,6,(digits "121212102120202"),(digits "1212220212")⟩,
  ⟨1,3,(digits "212002120020212"),(digits "0202121212")⟩,
  ⟨25,19,(digits "212121021202021"),(digits "22201220")⟩,
  ⟨5,6,(digits "021202021212121"),(digits "21200212")⟩,
  ⟨5,4,(digits "021212121021202"),(digits "020002020")⟩,
  ⟨5,5,(digits "121021202021212"),(digits "012121212")⟩,
  ⟨1,2,(digits "021200202122120"),(digits "202020202")⟩,
  ⟨7,5,(digits "212121021202021"),(digits "0202122120")⟩,
  ⟨1,2,(digits "120021200202122"),(digits "20212201212")⟩,
  ⟨25,19,(digits "121210212020212"),(digits "012200021")⟩,
  ⟨5,3,(digits "212020212121210"),(digits "120121212122")⟩,
  ⟨5,6,(digits "212121210212020"),(digits "20121221212")⟩,
  ⟨5,4,(digits "210212020212121"),(digits "020202120121")⟩]

theorem strip4_ok : Forward.inspect (digits "210212020212121") (digits "020202120121")
    strip4 (bits >>> 470) 328 (digits "102120202121212") (digits "2220122012")=true := by
  decide +kernel

def strip5 : Forward.Track := [
  ⟨1,2,(digits "212002021221200"),(digits "202121212201")⟩,
  ⟨7,8,(digits "121210212020212"),(digits "0020212002")⟩,
  ⟨1,3,(digits "200212002021221"),(digits "0200212020")⟩,
  ⟨7,5,(digits "212121210212020"),(digits "02121222020")⟩,
  ⟨5,5,(digits "210212020212121"),(digits "12212120200")⟩,
  ⟨1,3,(digits "212002021221200"),(digits "201220212")⟩,
  ⟨7,6,(digits "121210212020212"),(digits "0202020202")⟩,
  ⟨1,2,(digits "200212002021221"),(digits "21212220212")⟩,
  ⟨7,5,(digits "212121210212020"),(digits "020021202020")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "202002121222")⟩,
  ⟨7,8,pulse,(digits "00212222012")⟩,
  ⟨1,3,(digits "021221200212002"),(digits "020202120")⟩,
  ⟨7,5,(digits "212020212121210"),(digits "0212221200")⟩,
  ⟨5,5,(digits "212121210212020"),(digits "1220212212")⟩,
  ⟨1,3,(digits "221200212002021"),(digits "202122012")⟩,
  ⟨7,6,pulse,(digits "021201220")⟩]

theorem strip5_ok : Forward.inspect pulse (digits "021201220")
    strip5 (bits >>> 610) 424 (digits "210212020212121") (digits "020202120121")=true := by
  decide +kernel

def route : Forward.Track := (strip0++(strip1++(strip2++(strip3++(strip4++strip5)))))

theorem checked : Forward.inspect pulse (marker true) route bits 0 pulse (marker true)=true :=
  (Forward.join strip0_ok
    (Forward.join strip1_ok
    (Forward.join strip2_ok
    (Forward.join strip3_ok
    (Forward.join strip4_ok
    strip5_ok)))))

theorem active {x : Tape} {n i : Nat} (hn : 2≤n)
    (h : Ready x n pulse (15*i) (marker true)) (w : Window x n 708 record) :
    Ready x (n+708) pulse (15*(i+33)) (marker true) :=
  Pace.run hn checked rfl rfl h w

end High

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Pace
