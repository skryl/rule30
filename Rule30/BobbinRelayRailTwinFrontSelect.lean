import Rule30.BobbinRelayRailTwinAdvance
import Rule30.BobbinRelayRailTwinSelect

/-! Forward endpoint certificate for the selector. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 250000000
set_option maxRecDepth 16000

namespace FrontSelect

def strip0 : Forward.Track := [
  ⟨1,2,(digits "021221200212002"),(digits "2")⟩,
  ⟨7,5,(digits "212020212121210"),(digits "020")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "202")⟩,
  ⟨25,19,(digits "120202121212102"),(digits "01")⟩,
  ⟨1,2,(digits "020212212002120"),(digits "202")⟩,
  ⟨7,5,(digits "102120202121212"),(digits "0202")⟩,
  ⟨1,2,(digits "120020212212002"),(digits "2021")⟩,
  ⟨25,19,(digits "021202021212121"),(digits "01")⟩,
  ⟨1,2,(digits "200202122120021"),(digits "202")⟩,
  ⟨7,5,(digits "121021202021212"),(digits "0202")⟩,
  ⟨1,2,(digits "021200202122120"),(digits "2021")⟩,
  ⟨25,19,(digits "210212020212121"),(digits "01")⟩,
  ⟨1,2,(digits "212002021221200"),(digits "202")⟩,
  ⟨7,5,(digits "121210212020212"),(digits "0202")⟩,
  ⟨1,2,(digits "200212002021221"),(digits "2021")⟩,
  ⟨25,19,(digits "212102120202121"),(digits "01")⟩]

theorem strip0_ok : Forward.inspect (digits "212102120202121") (digits "01")
    strip0 (selectorBits >>> 0) 0 pulse [cold]=true := by
  decide +kernel

def strip1 : Forward.Track := [
  ⟨1,2,(digits "002120020212212"),(digits "202")⟩,
  ⟨7,5,(digits "121212102120202"),(digits "0202")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "2021")⟩,
  ⟨25,19,(digits "212121021202021"),(digits "01")⟩,
  ⟨1,2,(digits "120021200202122"),(digits "202")⟩,
  ⟨7,5,(digits "021212121021202"),(digits "0202")⟩,
  ⟨1,2,(digits "122120021200202"),(digits "2021")⟩,
  ⟨25,19,(digits "212121210212020"),(digits "01")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "202")⟩,
  ⟨7,5,pulse,(digits "0202")⟩,
  ⟨1,2,(digits "021221200212002"),(digits "2021")⟩,
  ⟨7,8,(digits "212020212121210"),(digits "002")⟩,
  ⟨1,3,(digits "002021221200212"),(digits "020")⟩,
  ⟨7,5,(digits "210212020212121"),(digits "0212")⟩,
  ⟨5,5,pulse,(digits "122")⟩,
  ⟨5,6,(digits "121210212020212"),(digits "2")⟩]

theorem strip1_ok : Forward.inspect (digits "121210212020212") (digits "2")
    strip1 (selectorBits >>> 168) 112 (digits "212102120202121") (digits "01")=true := by
  decide +kernel

def strip2 : Forward.Track := [
  ⟨1,1,(digits "200212002021221"),(digits "02")⟩,
  ⟨7,6,(digits "212121210212020"),(digits "1212")⟩,
  ⟨5,5,(digits "210212020212121"),(digits "1212")⟩,
  ⟨1,3,(digits "212002021221200"),(digits "02")⟩,
  ⟨25,19,(digits "102120202121212"),(digits "2")⟩,
  ⟨1,1,(digits "120020212212002"),(digits "02")⟩,
  ⟨7,6,(digits "212102120202121"),(digits "1212")⟩,
  ⟨1,1,(digits "002120020212212"),(digits "1221")⟩,
  ⟨25,20,(digits "121021202021212"),(digits "122")⟩,
  ⟨1,3,(digits "021200202122120"),(digits "20")⟩,
  ⟨7,6,(digits "212121021202021"),[cold]⟩,
  ⟨1,2,(digits "120021200202122"),(digits "2")⟩,
  ⟨25,17,(digits "121210212020212"),(digits "1")⟩,
  ⟨1,3,(digits "200212002021221"),(digits "2")⟩,
  ⟨7,6,(digits "212121210212020"),[cold]⟩,
  ⟨1,2,(digits "221200212002021"),(digits "2")⟩]

theorem strip2_ok : Forward.inspect (digits "221200212002021") (digits "2")
    strip2 (selectorBits >>> 302) 204 (digits "121210212020212") (digits "2")=true := by
  decide +kernel

def strip3 : Forward.Track := [
  ⟨25,17,(digits "121212102120202"),(digits "1")⟩,
  ⟨1,3,(digits "212002120020212"),(digits "2")⟩,
  ⟨7,6,(digits "202121212102120"),[cold]⟩,
  ⟨1,2,(digits "212212002120020"),(digits "2")⟩,
  ⟨25,17,(digits "021212121021202"),(digits "1")⟩,
  ⟨5,6,(digits "121021202021212"),(digits "2")⟩,
  ⟨1,1,(digits "021200202122120"),(digits "02")⟩,
  ⟨7,6,(digits "212121021202021"),(digits "1212")⟩,
  ⟨5,5,(digits "021202021212121"),(digits "1212")⟩,
  ⟨1,3,(digits "200202122120021"),(digits "02")⟩,
  ⟨25,19,(digits "212020212121210"),(digits "2")⟩,
  ⟨1,1,(digits "002021221200212"),(digits "02")⟩,
  ⟨7,6,(digits "210212020212121"),(digits "1212")⟩,
  ⟨1,1,(digits "212002021221200"),(digits "1221")⟩,
  ⟨7,8,(digits "121210212020212"),(digits "020")⟩,
  ⟨1,2,(digits "200212002021221"),(digits "202")⟩]

theorem strip3_ok : Forward.inspect (digits "200212002021221") (digits "202")
    strip3 (selectorBits >>> 450) 305 (digits "221200212002021") (digits "2")=true := by
  decide +kernel

def strip4 : Forward.Track := [
  ⟨25,19,(digits "212102120202121"),(digits "01")⟩,
  ⟨1,2,(digits "002120020212212"),(digits "202")⟩,
  ⟨7,5,(digits "121212102120202"),(digits "0202")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "2021")⟩,
  ⟨7,8,(digits "202121212102120"),(digits "002")⟩,
  ⟨1,3,(digits "212212002120020"),(digits "020")⟩,
  ⟨7,5,(digits "120202121212102"),(digits "0212")⟩,
  ⟨1,3,(digits "020212212002120"),(digits "202")⟩,
  ⟨7,6,(digits "102120202121212"),(digits "0200")⟩,
  ⟨5,5,(digits "202121212102120"),(digits "0121")⟩,
  ⟨1,2,(digits "212212002120020"),(digits "2020")⟩,
  ⟨25,17,(digits "021212121021202"),(digits "1212")⟩,
  ⟨5,6,(digits "121021202021212"),(digits "22")⟩,
  ⟨5,6,(digits "202021212121021"),(digits "2")⟩,
  ⟨1,1,(digits "202122120021200"),(digits "02")⟩,
  ⟨7,6,(digits "021202021212121"),(digits "1212")⟩]

theorem strip4_ok : Forward.inspect (digits "021202021212121") (digits "1212")
    strip4 (selectorBits >>> 602) 408 (digits "200212002021221") (digits "202")=true := by
  decide +kernel

def strip5 : Forward.Track := [
  ⟨1,1,(digits "200202122120021"),(digits "1221")⟩,
  ⟨25,20,(digits "212020212121210"),(digits "122")⟩,
  ⟨5,6,(digits "212121210212020"),(digits "2")⟩,
  ⟨1,1,(digits "221200212002021"),(digits "02")⟩,
  ⟨7,6,pulse,(digits "1212")⟩,
  ⟨1,1,(digits "021221200212002"),(digits "1221")⟩,
  ⟨25,20,(digits "202121212102120"),(digits "122")⟩,
  ⟨1,3,(digits "212212002120020"),(digits "20")⟩,
  ⟨7,6,(digits "120202121212102"),[cold]⟩,
  ⟨1,2,(digits "020212212002120"),(digits "2")⟩,
  ⟨25,17,(digits "202021212121021"),(digits "1")⟩,
  ⟨1,3,(digits "202122120021200"),(digits "2")⟩,
  ⟨7,6,(digits "021202021212121"),[cold]⟩,
  ⟨1,2,(digits "200202122120021"),(digits "2")⟩,
  ⟨25,17,(digits "212020212121210"),(digits "1")⟩,
  ⟨1,3,(digits "002021221200212"),(digits "2")⟩]

theorem strip5_ok : Forward.inspect (digits "002021221200212") (digits "2")
    strip5 (selectorBits >>> 740) 504 (digits "021202021212121") (digits "1212")=true := by
  decide +kernel

def strip6 : Forward.Track := [
  ⟨7,6,(digits "210212020212121"),[cold]⟩,
  ⟨1,2,(digits "212002021221200"),(digits "2")⟩,
  ⟨25,17,(digits "102120202121212"),(digits "1")⟩,
  ⟨1,3,(digits "120020212212002"),(digits "2")⟩,
  ⟨7,6,(digits "212102120202121"),[cold]⟩,
  ⟨1,2,(digits "002120020212212"),(digits "2")⟩,
  ⟨25,17,(digits "121021202021212"),(digits "1")⟩,
  ⟨1,3,(digits "021200202122120"),(digits "2")⟩,
  ⟨7,6,(digits "212121021202021"),[cold]⟩,
  ⟨1,2,(digits "120021200202122"),(digits "2")⟩,
  ⟨25,17,(digits "121210212020212"),(digits "1")⟩,
  ⟨1,3,(digits "200212002021221"),(digits "2")⟩,
  ⟨7,6,(digits "212121210212020"),[cold]⟩,
  ⟨1,2,(digits "221200212002021"),(digits "2")⟩,
  ⟨25,17,(digits "121212102120202"),(digits "1")⟩,
  ⟨1,3,(digits "212002120020212"),(digits "2")⟩]

theorem strip6_ok : Forward.inspect (digits "212002120020212") (digits "2")
    strip6 (selectorBits >>> 906) 618 (digits "002021221200212") (digits "2")=true := by
  decide +kernel

def strip7 : Forward.Track := [
  ⟨7,6,(digits "202121212102120"),[cold]⟩,
  ⟨1,2,(digits "212212002120020"),(digits "2")⟩,
  ⟨25,17,(digits "021212121021202"),(digits "1")⟩,
  ⟨1,3,(digits "122120021200202"),(digits "2")⟩,
  ⟨7,6,(digits "202021212121021"),[cold]⟩,
  ⟨1,2,(digits "202122120021200"),(digits "2")⟩,
  ⟨25,17,pulse,(digits "1")⟩,
  ⟨1,3,(digits "021221200212002"),(digits "2")⟩,
  ⟨7,6,(digits "212020212121210"),[cold]⟩,
  ⟨1,2,(digits "002021221200212"),(digits "2")⟩,
  ⟨25,17,(digits "120202121212102"),(digits "1")⟩,
  ⟨5,6,(digits "121212102120202"),(digits "2")⟩,
  ⟨1,1,(digits "212002120020212"),(digits "02")⟩,
  ⟨7,6,(digits "202121212102120"),(digits "1212")⟩,
  ⟨5,5,(digits "212102120202121"),(digits "1212")⟩,
  ⟨5,6,(digits "120202121212102"),(digits "202")⟩]

theorem strip7_ok : Forward.inspect (digits "120202121212102") (digits "202")
    strip7 (selectorBits >>> 1074) 730 (digits "212002120020212") (digits "2")=true := by
  decide +kernel

def strip8 : Forward.Track := [
  ⟨5,4,(digits "121212102120202"),(digits "0200")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "2020")⟩,
  ⟨25,19,(digits "212121021202021"),(digits "012")⟩,
  ⟨1,2,(digits "120021200202122"),(digits "202")⟩,
  ⟨25,17,(digits "121210212020212"),(digits "121")⟩,
  ⟨1,3,(digits "200212002021221"),(digits "212")⟩,
  ⟨7,6,(digits "212121210212020"),(digits "0121")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "2020")⟩,
  ⟨25,17,(digits "121212102120202"),(digits "1212")⟩,
  ⟨1,3,(digits "212002120020212"),(digits "212")⟩,
  ⟨7,6,(digits "202121212102120"),(digits "0121")⟩,
  ⟨1,2,(digits "212212002120020"),(digits "2020")⟩,
  ⟨25,17,(digits "021212121021202"),(digits "1212")⟩,
  ⟨1,3,(digits "122120021200202"),(digits "212")⟩,
  ⟨7,6,(digits "202021212121021"),(digits "0121")⟩,
  ⟨1,2,(digits "202122120021200"),(digits "2020")⟩]

theorem strip8_ok : Forward.inspect (digits "202122120021200") (digits "2020")
    strip8 (selectorBits >>> 1230) 835 (digits "120202121212102") (digits "202")=true := by
  decide +kernel

def strip9 : Forward.Track := [
  ⟨7,5,(digits "021202021212121"),(digits "0202")⟩,
  ⟨1,2,(digits "200202122120021"),(digits "2021")⟩,
  ⟨25,19,(digits "212020212121210"),(digits "01")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "202")⟩,
  ⟨7,5,(digits "210212020212121"),(digits "0202")⟩,
  ⟨1,2,(digits "212002021221200"),(digits "2021")⟩,
  ⟨25,19,(digits "102120202121212"),(digits "01")⟩,
  ⟨1,2,(digits "120020212212002"),(digits "202")⟩,
  ⟨7,5,(digits "212102120202121"),(digits "0202")⟩,
  ⟨1,2,(digits "002120020212212"),(digits "2021")⟩,
  ⟨25,19,(digits "121021202021212"),(digits "01")⟩,
  ⟨1,2,(digits "021200202122120"),(digits "202")⟩,
  ⟨7,5,(digits "212121021202021"),(digits "0202")⟩,
  ⟨1,2,(digits "120021200202122"),(digits "2021")⟩,
  ⟨25,19,(digits "121210212020212"),(digits "01")⟩,
  ⟨1,2,(digits "200212002021221"),(digits "202")⟩]

theorem strip9_ok : Forward.inspect (digits "200212002021221") (digits "202")
    strip9 (selectorBits >>> 1396) 946 (digits "202122120021200") (digits "2020")=true := by
  decide +kernel

def strip10 : Forward.Track := [
  ⟨7,5,(digits "212121210212020"),(digits "0202")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "2021")⟩,
  ⟨25,19,(digits "121212102120202"),(digits "01")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "202")⟩,
  ⟨7,5,(digits "202121212102120"),(digits "0202")⟩,
  ⟨1,2,(digits "212212002120020"),(digits "2021")⟩,
  ⟨25,19,(digits "021212121021202"),(digits "01")⟩,
  ⟨1,2,(digits "122120021200202"),(digits "202")⟩,
  ⟨7,5,(digits "202021212121021"),(digits "0202")⟩,
  ⟨1,2,(digits "202122120021200"),(digits "2021")⟩,
  ⟨25,19,pulse,[cold]⟩]

theorem strip10_ok : Forward.inspect pulse [cold]
    strip10 (selectorBits >>> 1564) 1058 (digits "200212002021221") (digits "202")=true := by
  decide +kernel

def route : Forward.Track := (strip0++(strip1++(strip2++(strip3++(strip4++(strip5++(strip6++(strip7++(strip8++(strip9++strip10))))))))))

theorem checked : Forward.inspect pulse [cold] route (selectorBits) 0 pulse [cold]=true :=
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
    strip10_ok))))))))))

theorem active {x : Tape} {n i : Nat} (hn : 2≤n) (u : At x n pulse) (h : Ahead x n i)
    (p : Window x n 1687 selector) :
    Ahead x (n+1687) (i+76) :=
  run_path hn checked rfl rfl u h p

end FrontSelect

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
