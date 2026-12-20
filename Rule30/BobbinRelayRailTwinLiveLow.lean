import Rule30.BobbinRelayRailTwinLive

/-! Forward certificate for gain 75. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Live
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 250000000
set_option maxRecDepth 16000

namespace Low

def strip0 : Forward.Track := [
  ⟨5,3,(digits "121210212020212"),(digits "12121221202")⟩,
  ⟨5,6,(digits "212020212121210"),(digits "20202020212")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "12220212121")⟩,
  ⟨25,20,(digits "120202121212102"),(digits "122120202")⟩,
  ⟨1,3,(digits "020212212002120"),(digits "201212020")⟩,
  ⟨7,6,(digits "102120202121212"),(digits "020202020")⟩,
  ⟨1,2,(digits "120020212212002"),(digits "212122202")⟩,
  ⟨25,17,(digits "021202021212121"),(digits "122021212")⟩,
  ⟨1,3,(digits "200202122120021"),(digits "20212212")⟩,
  ⟨7,6,(digits "121021202021212"),(digits "021201212")⟩,
  ⟨1,2,(digits "021200202122120"),(digits "21222120")⟩,
  ⟨25,17,(digits "210212020212121"),(digits "12202021")⟩,
  ⟨1,3,(digits "212002021221200"),(digits "202121212")⟩,
  ⟨7,6,(digits "121210212020212"),(digits "0212002122")⟩,
  ⟨5,3,(digits "212020212121210"),(digits "12121212012")⟩,
  ⟨5,6,(digits "212121210212020"),(digits "20202120202")⟩]

theorem strip0_ok : Forward.inspect (digits "212121210212020") (digits "20202120202")
    strip0 (bits >>> 0) 0 pulse (digits "00001212120")=true := by
  decide +kernel

def strip1 : Forward.Track := [
  ⟨5,4,(digits "210212020212121"),(digits "02002122020")⟩,
  ⟨1,2,(digits "212002021221200"),(digits "2020020200")⟩,
  ⟨7,8,(digits "121210212020212"),(digits "002122120")⟩,
  ⟨1,3,(digits "200212002021221"),(digits "02021222")⟩,
  ⟨7,5,(digits "212121210212020"),(digits "021221212")⟩,
  ⟨5,5,(digits "210212020212121"),(digits "122020212")⟩,
  ⟨5,6,pulse,(digits "21212212")⟩,
  ⟨5,4,(digits "121210212020212"),(digits "0200202020")⟩,
  ⟨5,5,(digits "212020212121210"),(digits "012120002")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "202020200")⟩,
  ⟨7,5,(digits "210212020212121"),(digits "0202122120")⟩,
  ⟨1,2,(digits "212002021221200"),(digits "20212201212")⟩,
  ⟨7,8,(digits "121210212020212"),(digits "00212212")⟩,
  ⟨1,3,(digits "200212002021221"),(digits "0202122")⟩,
  ⟨7,5,(digits "212121210212020"),(digits "021221212")⟩,
  ⟨5,5,(digits "210212020212121"),(digits "122020212")⟩]

theorem strip1_ok : Forward.inspect (digits "210212020212121") (digits "122020212")
    strip1 (bits >>> 154) 105 (digits "212121210212020") (digits "20202120202")=true := by
  decide +kernel

def strip2 : Forward.Track := [
  ⟨1,3,(digits "212002021221200"),(digits "202121212")⟩,
  ⟨7,6,(digits "121210212020212"),(digits "0212002122")⟩,
  ⟨1,2,(digits "200212002021221"),(digits "2122220122")⟩,
  ⟨25,17,(digits "212102120202121"),(digits "1220202122")⟩,
  ⟨1,3,(digits "002120020212212"),(digits "202121212")⟩,
  ⟨7,6,(digits "121212102120202"),(digits "0212002122")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "2122220122")⟩,
  ⟨25,17,(digits "212121021202021"),(digits "1220202122")⟩,
  ⟨1,3,(digits "120021200202122"),(digits "202121212")⟩,
  ⟨7,6,(digits "021212121021202"),(digits "0212002122")⟩,
  ⟨1,2,(digits "122120021200202"),(digits "2122220122")⟩,
  ⟨25,17,(digits "212121210212020"),(digits "1220202122")⟩,
  ⟨1,3,(digits "221200212002021"),(digits "202121212")⟩,
  ⟨7,6,pulse,(digits "0212002122")⟩,
  ⟨1,2,(digits "021221200212002"),(digits "2122220122")⟩,
  ⟨25,17,(digits "202121212102120"),(digits "1220202122")⟩]

theorem strip2_ok : Forward.inspect (digits "202121212102120") (digits "1220202122")
    strip2 (bits >>> 256) 177 (digits "210212020212121") (digits "122020212")=true := by
  decide +kernel

def strip3 : Forward.Track := [
  ⟨1,3,(digits "212212002120020"),(digits "202121212")⟩,
  ⟨7,6,(digits "120202121212102"),(digits "0212002122")⟩,
  ⟨1,2,(digits "020212212002120"),(digits "2122220122")⟩,
  ⟨25,17,(digits "202021212121021"),(digits "1220202122")⟩,
  ⟨1,3,(digits "202122120021200"),(digits "202121212")⟩,
  ⟨7,6,(digits "021202021212121"),(digits "0212002122")⟩,
  ⟨1,2,(digits "200202122120021"),(digits "2122220122")⟩,
  ⟨25,17,(digits "212020212121210"),(digits "1220202122")⟩,
  ⟨1,3,(digits "002021221200212"),(digits "202121212")⟩,
  ⟨7,6,(digits "210212020212121"),(digits "0212002122")⟩,
  ⟨1,2,(digits "212002021221200"),(digits "2122220122")⟩,
  ⟨25,17,(digits "102120202121212"),(digits "1220202122")⟩,
  ⟨1,3,(digits "120020212212002"),(digits "202121212")⟩,
  ⟨7,6,(digits "212102120202121"),(digits "0212002122")⟩,
  ⟨1,2,(digits "002120020212212"),(digits "2122220122")⟩,
  ⟨7,5,(digits "121212102120202"),(digits "02002122121")⟩]

theorem strip3_ok : Forward.inspect (digits "121212102120202") (digits "02002122121")
    strip3 (bits >>> 424) 289 (digits "202121212102120") (digits "1220202122")=true := by
  decide +kernel

def strip4 : Forward.Track := [
  ⟨1,2,(digits "212002120020212"),(digits "20200202020")⟩,
  ⟨7,8,(digits "202121212102120"),(digits "002122120")⟩,
  ⟨1,3,(digits "212212002120020"),(digits "02021222")⟩,
  ⟨7,5,(digits "120202121212102"),(digits "021221212")⟩,
  ⟨5,5,(digits "121212102120202"),(digits "122020212")⟩,
  ⟨5,6,(digits "102120202121212"),(digits "21212212")⟩,
  ⟨5,4,(digits "202121212102120"),(digits "0200202020")⟩,
  ⟨5,5,(digits "212102120202121"),(digits "012120002")⟩,
  ⟨1,2,(digits "002120020212212"),(digits "202020200")⟩,
  ⟨25,17,(digits "121021202021212"),(digits "121222021")⟩,
  ⟨5,6,(digits "202021212121021"),(digits "2220212")⟩,
  ⟨5,6,(digits "212121021202021"),(digits "2121212")⟩,
  ⟨5,4,(digits "021202021212121"),(digits "02002122")⟩,
  ⟨1,2,(digits "200202122120021"),(digits "121221212")⟩,
  ⟨7,6,(digits "121021202021212"),(digits "1212201220")⟩,
  ⟨1,3,(digits "021200202122120"),(digits "020201222")⟩]

theorem strip4_ok : Forward.inspect (digits "021200202122120") (digits "020201222")
    strip4 (bits >>> 574) 389 (digits "121212102120202") (digits "02002122121")=true := by
  decide +kernel

def strip5 : Forward.Track := [
  ⟨25,19,(digits "210212020212121"),(digits "2220122")⟩,
  ⟨5,6,pulse,(digits "212002")⟩,
  ⟨1,1,(digits "021221200212002"),(digits "02020212")⟩,
  ⟨7,6,(digits "212020212121210"),(digits "12121200")⟩,
  ⟨5,5,(digits "212121210212020"),(digits "121200212")⟩,
  ⟨1,3,(digits "221200212002021"),(digits "02120202")⟩,
  ⟨25,19,(digits "121212102120202"),(digits "222021")⟩,
  ⟨1,1,(digits "212002120020212"),(digits "0202002")⟩,
  ⟨7,6,(digits "202121212102120"),(digits "121212020")⟩,
  ⟨1,1,(digits "212212002120020"),(digits "12212001212")⟩,
  ⟨25,20,(digits "021212121021202"),(digits "12220212")⟩,
  ⟨1,3,(digits "122120021200202"),(digits "2001220")⟩,
  ⟨7,6,(digits "202021212121021"),(digits "01212020")⟩,
  ⟨1,2,(digits "202122120021200"),(digits "2020200")⟩,
  ⟨25,17,pulse,(digits "121222")⟩,
  ⟨1,3,(digits "021221200212002"),(digits "21212")⟩]

theorem strip5_ok : Forward.inspect (digits "021221200212002") (digits "21212")
    strip5 (bits >>> 692) 473 (digits "021200202122120") (digits "020201222")=true := by
  decide +kernel

def strip6 : Forward.Track := [
  ⟨7,6,(digits "212020212121210"),(digits "01212")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "20202")⟩,
  ⟨25,17,(digits "120202121212102"),(digits "12122")⟩,
  ⟨1,3,(digits "020212212002120"),(digits "21212")⟩,
  ⟨7,6,(digits "102120202121212"),(digits "01212")⟩,
  ⟨1,2,(digits "120020212212002"),(digits "20202")⟩,
  ⟨7,5,(digits "212102120202121"),(digits "0202122")⟩,
  ⟨1,2,(digits "002120020212212"),(digits "2021220")⟩,
  ⟨7,8,(digits "121212102120202"),(digits "002122")⟩,
  ⟨1,3,(digits "212002120020212"),(digits "0202")⟩,
  ⟨7,5,(digits "202121212102120"),(digits "02122")⟩,
  ⟨5,5,(digits "212102120202121"),(digits "12202")⟩,
  ⟨1,3,(digits "002120020212212"),(digits "20212")⟩,
  ⟨7,6,(digits "121212102120202"),(digits "02120")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "21222")⟩,
  ⟨7,5,(digits "202121212102120"),(digits "0200212")⟩]

theorem strip6_ok : Forward.inspect (digits "202121212102120") (digits "0200212")
    strip6 (bits >>> 862) 591 (digits "021221200212002") (digits "21212")=true := by
  decide +kernel

def strip7 : Forward.Track := [
  ⟨1,2,(digits "212212002120020"),(digits "202002")⟩,
  ⟨7,8,(digits "120202121212102"),(digits "002122")⟩,
  ⟨1,3,(digits "020212212002120"),(digits "0202")⟩,
  ⟨7,5,(digits "102120202121212"),(digits "02122")⟩,
  ⟨5,5,(digits "202121212102120"),(digits "12202")⟩,
  ⟨5,6,(digits "212102120202121"),(digits "21212")⟩,
  ⟨5,4,(digits "120202121212102"),(digits "02002")⟩,
  ⟨5,5,(digits "121212102120202"),(digits "012120")⟩,
  ⟨5,3,(digits "102120202121212"),(digits "12002122")⟩,
  ⟨5,6,(digits "202121212102120"),(digits "2021220")⟩,
  ⟨5,4,(digits "212102120202121"),(digits "02001212")⟩,
  ⟨5,8,(digits "120202121212102"),(digits "12212")⟩,
  ⟨1,3,(digits "020212212002120"),(digits "1220")⟩,
  ⟨25,19,(digits "202021212121021"),(digits "12")⟩,
  ⟨1,3,(digits "202122120021200"),(digits "2")⟩,
  ⟨7,6,(digits "021202021212121"),[cold]⟩]

theorem strip7_ok : Forward.inspect (digits "021202021212121") [cold]
    strip7 (bits >>> 980) 671 (digits "202121212102120") (digits "0200212")=true := by
  decide +kernel

def strip8 : Forward.Track := [
  ⟨1,2,(digits "200202122120021"),(digits "2")⟩,
  ⟨7,5,(digits "121021202021212"),(digits "020")⟩,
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
    strip8 (bits >>> 1102) 761 (digits "021202021212121") [cold]=true := by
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
    strip9 (bits >>> 1270) 873 (digits "212121210212020") [cold]=true := by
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
    strip10 (bits >>> 1438) 985 (digits "102120202121212") [cold]=true := by
  decide +kernel

def strip11 : Forward.Track := [
  ⟨1,2,(digits "122120021200202"),(digits "2")⟩,
  ⟨7,5,(digits "202021212121021"),(digits "020")⟩,
  ⟨1,2,(digits "202122120021200"),(digits "202")⟩,
  ⟨25,19,pulse,[cold]⟩]

theorem strip11_ok : Forward.inspect pulse [cold]
    strip11 (bits >>> 1606) 1097 (digits "021212121021202") [cold]=true := by
  decide +kernel

def route : Forward.Track := (strip0++(strip1++(strip2++(strip3++(strip4++(strip5++(strip6++(strip7++(strip8++(strip9++(strip10++strip11)))))))))))

theorem checked : Forward.inspect pulse [cold] route bits 0 pulse (marker false)=true :=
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
    (h : Ready x n pulse (15*i) (marker false)) (w : Window x n 1648 record) :
    Ahead x (n+1648) (i+75) :=
  Live.run hn checked rfl rfl h w

end Low

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Live
