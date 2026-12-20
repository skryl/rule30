import Rule30.BobbinRelayRailTwinLive

/-! Forward certificate for gain 76. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Live
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 250000000
set_option maxRecDepth 16000

namespace High

def strip0 : Forward.Track := [
  ⟨5,3,(digits "121210212020212"),(digits "12002122021")⟩,
  ⟨5,6,(digits "212020212121210"),(digits "20212202122")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "12212122121")⟩,
  ⟨25,20,(digits "120202121212102"),(digits "122202121")⟩,
  ⟨1,3,(digits "020212212002120"),(digits "200122012")⟩,
  ⟨7,6,(digits "102120202121212"),(digits "0121202020")⟩,
  ⟨1,2,(digits "120020212212002"),(digits "20202001212")⟩,
  ⟨25,17,(digits "021202021212121"),(digits "12122202122")⟩,
  ⟨1,3,(digits "200202122120021"),(digits "212120202")⟩,
  ⟨7,6,(digits "121021202021212"),(digits "012120200")⟩,
  ⟨1,2,(digits "021200202122120"),(digits "20202000")⟩,
  ⟨25,17,(digits "210212020212121"),(digits "12122202")⟩,
  ⟨1,3,(digits "212002021221200"),(digits "21212020")⟩,
  ⟨7,6,(digits "121210212020212"),(digits "012120200")⟩,
  ⟨5,3,(digits "212020212121210"),(digits "12002122020")⟩,
  ⟨5,6,(digits "212121210212020"),(digits "2021220212")⟩]

theorem strip0_ok : Forward.inspect (digits "212121210212020") (digits "2021220212")
    strip0 (bits >>> 0) 0 pulse (digits "01212020200")=true := by
  decide +kernel

def strip1 : Forward.Track := [
  ⟨5,4,(digits "210212020212121"),(digits "0200121212")⟩,
  ⟨1,2,(digits "212002021221200"),(digits "2020122012")⟩,
  ⟨7,8,(digits "121210212020212"),(digits "000202020")⟩,
  ⟨1,3,(digits "200212002021221"),(digits "12122202")⟩,
  ⟨7,5,(digits "212121210212020"),(digits "02021201212")⟩,
  ⟨5,5,(digits "210212020212121"),(digits "12121212202")⟩,
  ⟨5,6,pulse,(digits "2220122012")⟩,
  ⟨5,6,(digits "121210212020212"),(digits "21200212")⟩,
  ⟨5,4,(digits "212020212121210"),(digits "020002020")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "121212020")⟩,
  ⟨7,6,(digits "210212020212121"),(digits "1212220212")⟩,
  ⟨1,3,(digits "212002021221200"),(digits "0202121212")⟩,
  ⟨7,7,(digits "121210212020212"),(digits "020202020")⟩,
  ⟨1,2,(digits "200212002021221"),(digits "202121222")⟩,
  ⟨7,8,(digits "212121210212020"),(digits "0020212")⟩,
  ⟨5,10,(digits "210212020212121"),(digits "121212")⟩]

theorem strip1_ok : Forward.inspect (digits "210212020212121") (digits "121212")
    strip1 (bits >>> 154) 105 (digits "212121210212020") (digits "2021220212")=true := by
  decide +kernel

def strip2 : Forward.Track := [
  ⟨1,3,(digits "212002021221200"),(digits "02122")⟩,
  ⟨7,7,(digits "121210212020212"),(digits "0200")⟩,
  ⟨1,2,(digits "200212002021221"),(digits "2020")⟩,
  ⟨25,19,(digits "212102120202121"),(digits "01")⟩,
  ⟨1,2,(digits "002120020212212"),(digits "202")⟩,
  ⟨7,5,(digits "121212102120202"),(digits "0202")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "20212")⟩,
  ⟨25,19,(digits "212121021202021"),(digits "012")⟩,
  ⟨1,2,(digits "120021200202122"),(digits "202")⟩,
  ⟨7,5,(digits "021212121021202"),(digits "0202")⟩,
  ⟨1,2,(digits "122120021200202"),(digits "20212")⟩,
  ⟨25,19,(digits "212121210212020"),(digits "012")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "202")⟩,
  ⟨7,5,pulse,(digits "0202")⟩,
  ⟨1,2,(digits "021221200212002"),(digits "20212")⟩,
  ⟨25,19,(digits "202121212102120"),(digits "012")⟩]

theorem strip2_ok : Forward.inspect (digits "202121212102120") (digits "012")
    strip2 (bits >>> 256) 186 (digits "210212020212121") (digits "121212")=true := by
  decide +kernel

def strip3 : Forward.Track := [
  ⟨1,2,(digits "212212002120020"),(digits "202")⟩,
  ⟨7,5,(digits "120202121212102"),(digits "0202")⟩,
  ⟨1,2,(digits "020212212002120"),(digits "20212")⟩,
  ⟨25,19,(digits "202021212121021"),(digits "012")⟩,
  ⟨1,2,(digits "202122120021200"),(digits "202")⟩,
  ⟨7,5,(digits "021202021212121"),(digits "0202")⟩,
  ⟨1,2,(digits "200202122120021"),(digits "20212")⟩,
  ⟨25,19,(digits "212020212121210"),(digits "012")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "202")⟩,
  ⟨7,5,(digits "210212020212121"),(digits "0202")⟩,
  ⟨1,2,(digits "212002021221200"),(digits "20212")⟩,
  ⟨25,19,(digits "102120202121212"),(digits "012")⟩,
  ⟨1,2,(digits "120020212212002"),(digits "202")⟩,
  ⟨7,5,(digits "212102120202121"),(digits "0202")⟩,
  ⟨1,2,(digits "002120020212212"),(digits "20212")⟩,
  ⟨7,8,(digits "121212102120202"),(digits "002")⟩]

theorem strip3_ok : Forward.inspect (digits "121212102120202") (digits "002")
    strip3 (bits >>> 424) 301 (digits "202121212102120") (digits "012")=true := by
  decide +kernel

def strip4 : Forward.Track := [
  ⟨1,3,(digits "212002120020212"),(digits "020")⟩,
  ⟨7,5,(digits "202121212102120"),(digits "0212")⟩,
  ⟨1,3,(digits "212212002120020"),(digits "202")⟩,
  ⟨7,6,(digits "120202121212102"),(digits "0200")⟩,
  ⟨5,5,(digits "121212102120202"),(digits "01212")⟩,
  ⟨5,3,(digits "102120202121212"),(digits "1200212")⟩,
  ⟨5,6,(digits "202121212102120"),(digits "202122")⟩,
  ⟨5,4,(digits "212102120202121"),(digits "02001212")⟩,
  ⟨1,2,(digits "002120020212212"),(digits "20201220")⟩,
  ⟨25,19,(digits "121021202021212"),(digits "012200")⟩,
  ⟨5,3,(digits "202021212121021"),(digits "120121212")⟩,
  ⟨5,6,(digits "212121021202021"),(digits "2012122")⟩,
  ⟨5,4,(digits "021202021212121"),(digits "02020212")⟩,
  ⟨1,2,(digits "200202122120021"),(digits "202121212")⟩,
  ⟨7,8,(digits "121021202021212"),(digits "0020212")⟩,
  ⟨1,3,(digits "021200202122120"),(digits "02002")⟩]

theorem strip4_ok : Forward.inspect (digits "021200202122120") (digits "02002")
    strip4 (bits >>> 574) 402 (digits "121212102120202") (digits "002")=true := by
  decide +kernel

def strip5 : Forward.Track := [
  ⟨25,20,(digits "210212020212121"),(digits "002")⟩,
  ⟨5,3,pulse,(digits "12020")⟩,
  ⟨1,3,(digits "021221200212002"),(digits "01212")⟩,
  ⟨7,9,(digits "212020212121210"),(digits "202")⟩,
  ⟨5,4,(digits "212121210212020"),(digits "0200")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "2020")⟩,
  ⟨25,19,(digits "121212102120202"),(digits "01")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "202")⟩,
  ⟨7,5,(digits "202121212102120"),(digits "0202")⟩,
  ⟨1,2,(digits "212212002120020"),(digits "20212")⟩,
  ⟨25,19,(digits "021212121021202"),(digits "012")⟩,
  ⟨1,2,(digits "122120021200202"),(digits "202")⟩,
  ⟨7,5,(digits "202021212121021"),(digits "0202")⟩,
  ⟨1,2,(digits "202122120021200"),(digits "20212")⟩,
  ⟨25,19,pulse,(digits "012")⟩,
  ⟨1,2,(digits "021221200212002"),(digits "202")⟩]

theorem strip5_ok : Forward.inspect (digits "021221200212002") (digits "202")
    strip5 (bits >>> 692) 484 (digits "021200202122120") (digits "02002")=true := by
  decide +kernel

def strip6 : Forward.Track := [
  ⟨7,5,(digits "212020212121210"),(digits "0202")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "20212")⟩,
  ⟨25,19,(digits "120202121212102"),(digits "012")⟩,
  ⟨1,2,(digits "020212212002120"),(digits "202")⟩,
  ⟨7,5,(digits "102120202121212"),(digits "0202")⟩,
  ⟨1,2,(digits "120020212212002"),(digits "20212")⟩,
  ⟨7,8,(digits "212102120202121"),(digits "002")⟩,
  ⟨1,3,(digits "002120020212212"),(digits "020")⟩,
  ⟨7,5,(digits "121212102120202"),(digits "0212")⟩,
  ⟨1,3,(digits "212002120020212"),(digits "202")⟩,
  ⟨7,6,(digits "202121212102120"),(digits "0200")⟩,
  ⟨5,5,(digits "212102120202121"),(digits "01212")⟩,
  ⟨1,2,(digits "002120020212212"),(digits "20202")⟩,
  ⟨7,5,(digits "121212102120202"),(digits "0202122")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "2021220")⟩,
  ⟨7,8,(digits "202121212102120"),(digits "002122")⟩]

theorem strip6_ok : Forward.inspect (digits "202121212102120") (digits "002122")
    strip6 (bits >>> 862) 602 (digits "021221200212002") (digits "202")=true := by
  decide +kernel

def strip7 : Forward.Track := [
  ⟨1,3,(digits "212212002120020"),(digits "0202")⟩,
  ⟨7,5,(digits "120202121212102"),(digits "02122")⟩,
  ⟨1,3,(digits "020212212002120"),(digits "202")⟩,
  ⟨7,6,(digits "102120202121212"),(digits "0200")⟩,
  ⟨5,5,(digits "202121212102120"),(digits "01212")⟩,
  ⟨5,3,(digits "212102120202121"),(digits "1200212")⟩,
  ⟨5,6,(digits "120202121212102"),(digits "202122")⟩,
  ⟨5,4,(digits "121212102120202"),(digits "02001212")⟩,
  ⟨5,8,(digits "102120202121212"),(digits "12212")⟩,
  ⟨5,6,(digits "202121212102120"),(digits "2120")⟩,
  ⟨5,4,(digits "212102120202121"),(digits "02020")⟩,
  ⟨5,8,(digits "120202121212102"),(digits "1212")⟩,
  ⟨1,3,(digits "020212212002120"),(digits "02")⟩,
  ⟨25,19,(digits "202021212121021"),(digits "2")⟩,
  ⟨1,1,(digits "202122120021200"),(digits "02")⟩,
  ⟨7,6,(digits "021202021212121"),(digits "1212")⟩]

theorem strip7_ok : Forward.inspect (digits "021202021212121") (digits "1212")
    strip7 (bits >>> 980) 684 (digits "202121212102120") (digits "002122")=true := by
  decide +kernel

def strip8 : Forward.Track := [
  ⟨1,1,(digits "200202122120021"),(digits "12212")⟩,
  ⟨7,8,(digits "121021202021212"),(digits "020")⟩,
  ⟨1,2,(digits "021200202122120"),(digits "202")⟩,
  ⟨25,19,(digits "210212020212121"),[cold]⟩,
  ⟨1,2,(digits "212002021221200"),(digits "2")⟩,
  ⟨7,5,(digits "121210212020212"),(digits "020")⟩,
  ⟨1,2,(digits "200212002021221"),(digits "202")⟩,
  ⟨25,19,(digits "212102120202121"),[cold]⟩,
  ⟨1,2,(digits "002120020212212"),(digits "2")⟩,
  ⟨7,5,(digits "121212102120202"),(digits "020")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "202")⟩,
  ⟨25,19,(digits "212121021202021"),[cold]⟩,
  ⟨1,2,(digits "120021200202122"),(digits "2")⟩,
  ⟨7,5,(digits "021212121021202"),(digits "020")⟩,
  ⟨1,2,(digits "122120021200202"),(digits "202")⟩,
  ⟨25,19,(digits "212121210212020"),[cold]⟩]

theorem strip8_ok : Forward.inspect (digits "212121210212020") [cold]
    strip8 (bits >>> 1102) 774 (digits "021202021212121") (digits "1212")=true := by
  decide +kernel

def strip9 : Forward.Track := [
  ⟨1,2,(digits "221200212002021"),(digits "2")⟩,
  ⟨7,5,pulse,(digits "020")⟩,
  ⟨1,2,(digits "021221200212002"),(digits "202")⟩,
  ⟨25,19,(digits "202121212102120"),[cold]⟩,
  ⟨1,2,(digits "212212002120020"),(digits "2")⟩,
  ⟨7,5,(digits "120202121212102"),(digits "020")⟩,
  ⟨1,2,(digits "020212212002120"),(digits "202")⟩,
  ⟨25,19,(digits "202021212121021"),[cold]⟩,
  ⟨1,2,(digits "202122120021200"),(digits "2")⟩,
  ⟨7,5,(digits "021202021212121"),(digits "020")⟩,
  ⟨1,2,(digits "200202122120021"),(digits "202")⟩,
  ⟨25,19,(digits "212020212121210"),[cold]⟩,
  ⟨1,2,(digits "002021221200212"),(digits "2")⟩,
  ⟨7,5,(digits "210212020212121"),(digits "020")⟩,
  ⟨1,2,(digits "212002021221200"),(digits "202")⟩,
  ⟨25,19,(digits "102120202121212"),[cold]⟩]

theorem strip9_ok : Forward.inspect (digits "102120202121212") [cold]
    strip9 (bits >>> 1270) 888 (digits "212121210212020") [cold]=true := by
  decide +kernel

def strip10 : Forward.Track := [
  ⟨1,2,(digits "120020212212002"),(digits "2")⟩,
  ⟨7,5,(digits "212102120202121"),(digits "020")⟩,
  ⟨1,2,(digits "002120020212212"),(digits "202")⟩,
  ⟨25,19,(digits "121021202021212"),[cold]⟩,
  ⟨1,2,(digits "021200202122120"),(digits "2")⟩,
  ⟨7,5,(digits "212121021202021"),(digits "020")⟩,
  ⟨1,2,(digits "120021200202122"),(digits "202")⟩,
  ⟨25,19,(digits "121210212020212"),[cold]⟩,
  ⟨1,2,(digits "200212002021221"),(digits "2")⟩,
  ⟨7,5,(digits "212121210212020"),(digits "020")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "202")⟩,
  ⟨25,19,(digits "121212102120202"),[cold]⟩,
  ⟨1,2,(digits "212002120020212"),(digits "2")⟩,
  ⟨7,5,(digits "202121212102120"),(digits "020")⟩,
  ⟨1,2,(digits "212212002120020"),(digits "202")⟩,
  ⟨25,19,(digits "021212121021202"),[cold]⟩]

theorem strip10_ok : Forward.inspect (digits "021212121021202") [cold]
    strip10 (bits >>> 1438) 1000 (digits "102120202121212") [cold]=true := by
  decide +kernel

def strip11 : Forward.Track := [
  ⟨1,2,(digits "122120021200202"),(digits "2")⟩,
  ⟨7,5,(digits "202021212121021"),(digits "020")⟩,
  ⟨1,2,(digits "202122120021200"),(digits "202")⟩,
  ⟨25,19,pulse,[cold]⟩]

theorem strip11_ok : Forward.inspect pulse [cold]
    strip11 (bits >>> 1606) 1112 (digits "021212121021202") [cold]=true := by
  decide +kernel

def route : Forward.Track := (strip0++(strip1++(strip2++(strip3++(strip4++(strip5++(strip6++(strip7++(strip8++(strip9++(strip10++strip11)))))))))))

theorem checked : Forward.inspect pulse [cold] route bits 0 pulse (marker true)=true :=
  (Forward.join strip0_ok
    (Forward.join strip1_ok
    (Forward.join strip2_ok
    (Forward.join strip3_ok
    (Forward.join strip4_ok
    (Forward.join strip5_ok
    (Forward.join strip6_ok
    (Forward.join strip7_ok
    (Forward.join strip8_ok
    (Forward.join strip9_ok
    (Forward.join strip10_ok
    strip11_ok)))))))))))

theorem active {x : Tape} {n i : Nat} (hn : 2≤n)
    (h : Ready x n pulse (15*i) (marker true)) (w : Window x n 1648 record) :
    Ahead x (n+1648) (i+76) :=
  Live.run hn checked rfl rfl h w

end High

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Live
