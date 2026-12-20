import Rule30.BobbinRelayRailTwinStage

/-! Forward certificate for gain 132. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 250000000
set_option maxRecDepth 16000

namespace FrontHigh

def strip0 : Forward.Track := [
  ⟨1,2,(digits "021221200212002"),(digits "21222120")⟩,
  ⟨25,17,(digits "202121212102120"),(digits "12202021")⟩,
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
  ⟨7,6,(digits "212102120202121"),(digits "0212002122")⟩]

theorem strip0_ok : Forward.inspect (digits "212102120202121") (digits "0212002122")
    strip0 (bits >>> 0) 0 pulse (digits "021201212")=true := by
  decide +kernel

def strip1 : Forward.Track := [
  ⟨1,2,(digits "002120020212212"),(digits "2122220122")⟩,
  ⟨25,17,(digits "121021202021212"),(digits "1220202122")⟩,
  ⟨1,3,(digits "021200202122120"),(digits "202121212")⟩,
  ⟨7,6,(digits "212121021202021"),(digits "0212002122")⟩,
  ⟨1,2,(digits "120021200202122"),(digits "2122220122")⟩,
  ⟨25,17,(digits "121210212020212"),(digits "1220202122")⟩,
  ⟨1,3,(digits "200212002021221"),(digits "202121212")⟩,
  ⟨7,6,(digits "212121210212020"),(digits "0212002122")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "2122220122")⟩,
  ⟨25,17,(digits "121212102120202"),(digits "1220202122")⟩,
  ⟨1,3,(digits "212002120020212"),(digits "202121212")⟩,
  ⟨7,6,(digits "202121212102120"),(digits "0212002122")⟩,
  ⟨1,2,(digits "212212002120020"),(digits "2122220122")⟩,
  ⟨25,17,(digits "021212121021202"),(digits "1220202122")⟩,
  ⟨1,3,(digits "122120021200202"),(digits "202121212")⟩,
  ⟨7,6,(digits "202021212121021"),(digits "0212002122")⟩]

theorem strip1_ok : Forward.inspect (digits "202021212121021") (digits "0212002122")
    strip1 (bits >>> 168) 112 (digits "212102120202121") (digits "0212002122")=true := by
  decide +kernel

def strip2 : Forward.Track := [
  ⟨1,2,(digits "202122120021200"),(digits "2122220122")⟩,
  ⟨25,17,pulse,(digits "1220202122")⟩,
  ⟨1,3,(digits "021221200212002"),(digits "202121212")⟩,
  ⟨7,6,(digits "212020212121210"),(digits "0212002122")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "2122220122")⟩,
  ⟨25,17,(digits "120202121212102"),(digits "1220202122")⟩,
  ⟨1,3,(digits "020212212002120"),(digits "202121212")⟩,
  ⟨7,6,(digits "102120202121212"),(digits "0212002122")⟩,
  ⟨1,2,(digits "120020212212002"),(digits "2122220122")⟩,
  ⟨25,17,(digits "021202021212121"),(digits "1220202122")⟩,
  ⟨1,3,(digits "200202122120021"),(digits "202121212")⟩,
  ⟨7,6,(digits "121021202021212"),(digits "0212002122")⟩,
  ⟨1,2,(digits "021200202122120"),(digits "2122220122")⟩,
  ⟨25,17,(digits "210212020212121"),(digits "1220202122")⟩,
  ⟨1,3,(digits "212002021221200"),(digits "202121212")⟩,
  ⟨7,6,(digits "121210212020212"),(digits "0212002122")⟩]

theorem strip2_ok : Forward.inspect (digits "121210212020212") (digits "0212002122")
    strip2 (bits >>> 336) 224 (digits "202021212121021") (digits "0212002122")=true := by
  decide +kernel

def strip3 : Forward.Track := [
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
  ⟨25,17,(digits "202121212102120"),(digits "1220202122")⟩,
  ⟨1,3,(digits "212212002120020"),(digits "202121212")⟩,
  ⟨7,6,(digits "120202121212102"),(digits "0212002122")⟩]

theorem strip3_ok : Forward.inspect (digits "120202121212102") (digits "0212002122")
    strip3 (bits >>> 504) 336 (digits "121210212020212") (digits "0212002122")=true := by
  decide +kernel

def strip4 : Forward.Track := [
  ⟨1,2,(digits "020212212002120"),(digits "2122220122")⟩,
  ⟨25,17,(digits "202021212121021"),(digits "1220202122")⟩,
  ⟨1,3,(digits "202122120021200"),(digits "202121212")⟩,
  ⟨7,6,(digits "021202021212121"),(digits "0212002122")⟩,
  ⟨1,2,(digits "200202122120021"),(digits "2122220122")⟩,
  ⟨25,17,(digits "212020212121210"),(digits "1220202122")⟩,
  ⟨1,3,(digits "002021221200212"),(digits "202121212")⟩,
  ⟨7,6,(digits "210212020212121"),(digits "0212002122")⟩,
  ⟨5,3,pulse,(digits "121212120121")⟩,
  ⟨5,6,(digits "121210212020212"),(digits "20202120202")⟩,
  ⟨5,4,(digits "212020212121210"),(digits "02002122020")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "2020020200")⟩,
  ⟨7,8,(digits "210212020212121"),(digits "002122120")⟩,
  ⟨1,3,(digits "212002021221200"),(digits "02021222")⟩,
  ⟨7,5,(digits "121210212020212"),(digits "021221212")⟩,
  ⟨5,5,(digits "212020212121210"),(digits "122020212")⟩]

theorem strip4_ok : Forward.inspect (digits "212020212121210") (digits "122020212")
    strip4 (bits >>> 672) 448 (digits "120202121212102") (digits "0212002122")=true := by
  decide +kernel

def strip5 : Forward.Track := [
  ⟨1,3,(digits "002021221200212"),(digits "202121212")⟩,
  ⟨7,6,(digits "210212020212121"),(digits "0212002122")⟩,
  ⟨5,3,pulse,(digits "121212120121")⟩,
  ⟨5,6,(digits "121210212020212"),(digits "20202120202")⟩,
  ⟨5,4,(digits "212020212121210"),(digits "02002122020")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "2020020200")⟩,
  ⟨7,8,(digits "210212020212121"),(digits "002122120")⟩,
  ⟨1,3,(digits "212002021221200"),(digits "02021222")⟩,
  ⟨7,5,(digits "121210212020212"),(digits "021221212")⟩,
  ⟨5,5,(digits "212020212121210"),(digits "122020212")⟩,
  ⟨1,3,(digits "002021221200212"),(digits "202121212")⟩,
  ⟨7,6,(digits "210212020212121"),(digits "0212002122")⟩,
  ⟨5,3,pulse,(digits "121212120121")⟩,
  ⟨5,6,(digits "121210212020212"),(digits "20202120202")⟩,
  ⟨5,4,(digits "212020212121210"),(digits "02002122020")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "2020020200")⟩]

theorem strip5_ok : Forward.inspect (digits "002021221200212") (digits "2020020200")
    strip5 (bits >>> 808) 540 (digits "212020212121210") (digits "122020212")=true := by
  decide +kernel

def strip6 : Forward.Track := [
  ⟨7,8,(digits "210212020212121"),(digits "002122120")⟩,
  ⟨1,3,(digits "212002021221200"),(digits "02021222")⟩,
  ⟨7,5,(digits "121210212020212"),(digits "021221212")⟩,
  ⟨5,5,(digits "212020212121210"),(digits "122020212")⟩,
  ⟨1,3,(digits "002021221200212"),(digits "202121212")⟩,
  ⟨7,6,(digits "210212020212121"),(digits "0212002122")⟩,
  ⟨1,2,(digits "212002021221200"),(digits "2122220122")⟩,
  ⟨25,17,(digits "102120202121212"),(digits "1220202122")⟩,
  ⟨1,3,(digits "120020212212002"),(digits "202121212")⟩,
  ⟨7,6,(digits "212102120202121"),(digits "0212002122")⟩,
  ⟨1,2,(digits "002120020212212"),(digits "2122220122")⟩,
  ⟨25,17,(digits "121021202021212"),(digits "1220202122")⟩,
  ⟨1,3,(digits "021200202122120"),(digits "202121212")⟩,
  ⟨7,6,(digits "212121021202021"),(digits "0212002122")⟩,
  ⟨1,2,(digits "120021200202122"),(digits "2122220122")⟩,
  ⟨25,17,(digits "121210212020212"),(digits "1220202122")⟩]

theorem strip6_ok : Forward.inspect (digits "121210212020212") (digits "1220202122")
    strip6 (bits >>> 908) 609 (digits "002021221200212") (digits "2020020200")=true := by
  decide +kernel

def strip7 : Forward.Track := [
  ⟨1,3,(digits "200212002021221"),(digits "202121212")⟩,
  ⟨7,6,(digits "212121210212020"),(digits "0212002122")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "2122220122")⟩,
  ⟨25,17,(digits "121212102120202"),(digits "1220202122")⟩,
  ⟨1,3,(digits "212002120020212"),(digits "202121212")⟩,
  ⟨7,6,(digits "202121212102120"),(digits "0212002122")⟩,
  ⟨1,2,(digits "212212002120020"),(digits "2122220122")⟩,
  ⟨25,17,(digits "021212121021202"),(digits "1220202122")⟩,
  ⟨1,3,(digits "122120021200202"),(digits "202121212")⟩,
  ⟨7,6,(digits "202021212121021"),(digits "0212002122")⟩,
  ⟨1,2,(digits "202122120021200"),(digits "2122220122")⟩,
  ⟨25,17,pulse,(digits "1220202122")⟩,
  ⟨1,3,(digits "021221200212002"),(digits "202121212")⟩,
  ⟨7,6,(digits "212020212121210"),(digits "0212002122")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "2122220122")⟩,
  ⟨25,17,(digits "120202121212102"),(digits "1220202122")⟩]

theorem strip7_ok : Forward.inspect (digits "120202121212102") (digits "1220202122")
    strip7 (bits >>> 1062) 714 (digits "121210212020212") (digits "1220202122")=true := by
  decide +kernel

def strip8 : Forward.Track := [
  ⟨1,3,(digits "020212212002120"),(digits "202121212")⟩,
  ⟨7,6,(digits "102120202121212"),(digits "0212002122")⟩,
  ⟨1,2,(digits "120020212212002"),(digits "2122220122")⟩,
  ⟨25,17,(digits "021202021212121"),(digits "1220202122")⟩,
  ⟨1,3,(digits "200202122120021"),(digits "202121212")⟩,
  ⟨7,6,(digits "121021202021212"),(digits "0212002122")⟩,
  ⟨1,2,(digits "021200202122120"),(digits "2122220122")⟩,
  ⟨25,17,(digits "210212020212121"),(digits "1220202122")⟩,
  ⟨1,3,(digits "212002021221200"),(digits "202121212")⟩,
  ⟨7,6,(digits "121210212020212"),(digits "0212002122")⟩,
  ⟨1,2,(digits "200212002021221"),(digits "2122220122")⟩,
  ⟨25,17,(digits "212102120202121"),(digits "1220202122")⟩,
  ⟨1,3,(digits "002120020212212"),(digits "202121212")⟩,
  ⟨7,6,(digits "121212102120202"),(digits "0212002122")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "2122220122")⟩,
  ⟨25,17,(digits "212121021202021"),(digits "1220202122")⟩]

theorem strip8_ok : Forward.inspect (digits "212121021202021") (digits "1220202122")
    strip8 (bits >>> 1230) 826 (digits "120202121212102") (digits "1220202122")=true := by
  decide +kernel

def strip9 : Forward.Track := [
  ⟨1,3,(digits "120021200202122"),(digits "202121212")⟩,
  ⟨7,6,(digits "021212121021202"),(digits "0212002122")⟩,
  ⟨1,2,(digits "122120021200202"),(digits "2122220122")⟩,
  ⟨25,17,(digits "212121210212020"),(digits "1220202122")⟩,
  ⟨1,3,(digits "221200212002021"),(digits "202121212")⟩,
  ⟨7,6,pulse,(digits "0212002122")⟩,
  ⟨1,2,(digits "021221200212002"),(digits "2122220122")⟩,
  ⟨25,17,(digits "202121212102120"),(digits "1220202122")⟩,
  ⟨1,3,(digits "212212002120020"),(digits "202121212")⟩,
  ⟨7,6,(digits "120202121212102"),(digits "0212002122")⟩,
  ⟨1,2,(digits "020212212002120"),(digits "2122220122")⟩,
  ⟨25,17,(digits "202021212121021"),(digits "1220202122")⟩,
  ⟨1,3,(digits "202122120021200"),(digits "202121212")⟩,
  ⟨7,6,(digits "021202021212121"),(digits "0212002122")⟩,
  ⟨1,2,(digits "200202122120021"),(digits "2122220122")⟩,
  ⟨25,17,(digits "212020212121210"),(digits "1220202122")⟩]

theorem strip9_ok : Forward.inspect (digits "212020212121210") (digits "1220202122")
    strip9 (bits >>> 1398) 938 (digits "212121021202021") (digits "1220202122")=true := by
  decide +kernel

def strip10 : Forward.Track := [
  ⟨1,3,(digits "002021221200212"),(digits "202121212")⟩,
  ⟨7,6,(digits "210212020212121"),(digits "0212002122")⟩,
  ⟨1,2,(digits "212002021221200"),(digits "2122220122")⟩,
  ⟨25,17,(digits "102120202121212"),(digits "1220202122")⟩,
  ⟨1,3,(digits "120020212212002"),(digits "202121212")⟩,
  ⟨7,6,(digits "212102120202121"),(digits "0212002122")⟩,
  ⟨5,3,(digits "120202121212102"),(digits "121212120121")⟩,
  ⟨5,6,(digits "121212102120202"),(digits "20202120202")⟩,
  ⟨5,4,(digits "102120202121212"),(digits "02002122020")⟩,
  ⟨1,2,(digits "120020212212002"),(digits "2020020200")⟩,
  ⟨7,8,(digits "212102120202121"),(digits "002122120")⟩,
  ⟨1,3,(digits "002120020212212"),(digits "02021222")⟩,
  ⟨7,5,(digits "121212102120202"),(digits "021221212")⟩,
  ⟨5,5,(digits "102120202121212"),(digits "122020212")⟩,
  ⟨5,6,(digits "202121212102120"),(digits "21212212")⟩,
  ⟨5,4,(digits "212102120202121"),(digits "0200202020")⟩]

theorem strip10_ok : Forward.inspect (digits "212102120202121") (digits "0200202020")
    strip10 (bits >>> 1566) 1050 (digits "212020212121210") (digits "1220202122")=true := by
  decide +kernel

def strip11 : Forward.Track := [
  ⟨5,5,(digits "120202121212102"),(digits "012120002")⟩,
  ⟨1,2,(digits "020212212002120"),(digits "202020200")⟩,
  ⟨7,5,(digits "102120202121212"),(digits "0202122120")⟩,
  ⟨1,2,(digits "120020212212002"),(digits "20212201212")⟩,
  ⟨25,19,(digits "021202021212121"),(digits "012200021")⟩,
  ⟨5,3,(digits "021212121021202"),(digits "120121212122")⟩,
  ⟨5,6,(digits "121021202021212"),(digits "20121221212")⟩,
  ⟨5,4,(digits "202021212121021"),(digits "020202120121")⟩,
  ⟨1,2,(digits "202122120021200"),(digits "202121212201")⟩,
  ⟨7,8,(digits "021202021212121"),(digits "0020212002")⟩,
  ⟨1,3,(digits "200202122120021"),(digits "0200212020")⟩,
  ⟨25,20,(digits "212020212121210"),(digits "0020202")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "2001212")⟩,
  ⟨25,17,(digits "120202121212102"),(digits "1220202")⟩,
  ⟨1,3,(digits "020212212002120"),(digits "2021212")⟩,
  ⟨7,6,(digits "102120202121212"),(digits "0212002")⟩]

theorem strip11_ok : Forward.inspect (digits "102120202121212") (digits "0212002")
    strip11 (bits >>> 1686) 1133 (digits "212102120202121") (digits "0200202020")=true := by
  decide +kernel

def strip12 : Forward.Track := [
  ⟨1,2,(digits "120020212212002"),(digits "2122220")⟩,
  ⟨25,17,(digits "021202021212121"),(digits "12202021")⟩,
  ⟨1,3,(digits "200202122120021"),(digits "202121212")⟩,
  ⟨7,6,(digits "121021202021212"),(digits "0212002122")⟩,
  ⟨1,2,(digits "021200202122120"),(digits "2122220122")⟩,
  ⟨25,17,(digits "210212020212121"),(digits "1220202122")⟩,
  ⟨5,6,pulse,(digits "2121221212")⟩,
  ⟨1,1,(digits "021221200212002"),(digits "02020212212")⟩,
  ⟨7,6,(digits "212020212121210"),(digits "12121200012")⟩,
  ⟨1,1,(digits "002021221200212"),(digits "12212000002")⟩,
  ⟨7,8,(digits "210212020212121"),(digits "0200121212")⟩,
  ⟨1,2,(digits "212002021221200"),(digits "2020122012")⟩,
  ⟨7,8,(digits "121210212020212"),(digits "000202020")⟩,
  ⟨1,3,(digits "200212002021221"),(digits "12122202")⟩,
  ⟨7,5,(digits "212121210212020"),(digits "02021201212")⟩,
  ⟨5,5,(digits "210212020212121"),(digits "12121212202")⟩]

theorem strip12_ok : Forward.inspect (digits "210212020212121") (digits "12121212202")
    strip12 (bits >>> 1840) 1240 (digits "102120202121212") (digits "0212002")=true := by
  decide +kernel

def strip13 : Forward.Track := [
  ⟨1,3,(digits "212002021221200"),(digits "2120020200")⟩,
  ⟨7,6,(digits "121210212020212"),(digits "012120200")⟩,
  ⟨1,2,(digits "200212002021221"),(digits "20202000")⟩,
  ⟨25,17,(digits "212102120202121"),(digits "12122202")⟩,
  ⟨1,3,(digits "002120020212212"),(digits "21212020")⟩,
  ⟨7,6,(digits "121212102120202"),(digits "012120200")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "20202000")⟩,
  ⟨25,17,(digits "212121021202021"),(digits "12122202")⟩,
  ⟨1,3,(digits "120021200202122"),(digits "21212020")⟩,
  ⟨7,6,(digits "021212121021202"),(digits "012120200")⟩,
  ⟨1,2,(digits "122120021200202"),(digits "20202000")⟩,
  ⟨25,17,(digits "212121210212020"),(digits "12122202")⟩,
  ⟨1,3,(digits "221200212002021"),(digits "21212020")⟩,
  ⟨7,6,pulse,(digits "012120200")⟩,
  ⟨1,2,(digits "021221200212002"),(digits "20202000")⟩,
  ⟨25,17,(digits "202121212102120"),(digits "12122202")⟩]

theorem strip13_ok : Forward.inspect (digits "202121212102120") (digits "12122202")
    strip13 (bits >>> 1974) 1332 (digits "210212020212121") (digits "12121212202")=true := by
  decide +kernel

def strip14 : Forward.Track := [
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
  ⟨7,6,(digits "212102120202121"),(digits "012120200")⟩,
  ⟨1,2,(digits "002120020212212"),(digits "20202000")⟩,
  ⟨25,17,(digits "121021202021212"),(digits "12122202")⟩]

theorem strip14_ok : Forward.inspect (digits "121021202021212") (digits "12122202")
    strip14 (bits >>> 2142) 1444 (digits "202121212102120") (digits "12122202")=true := by
  decide +kernel

def strip15 : Forward.Track := [
  ⟨1,3,(digits "021200202122120"),(digits "21212020")⟩,
  ⟨7,6,(digits "212121021202021"),(digits "012120200")⟩,
  ⟨1,2,(digits "120021200202122"),(digits "20202000")⟩,
  ⟨25,17,(digits "121210212020212"),(digits "12122202")⟩,
  ⟨1,3,(digits "200212002021221"),(digits "21212020")⟩,
  ⟨7,6,(digits "212121210212020"),(digits "012120200")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "20202000")⟩,
  ⟨25,17,(digits "121212102120202"),(digits "12122202")⟩,
  ⟨1,3,(digits "212002120020212"),(digits "21212020")⟩,
  ⟨7,6,(digits "202121212102120"),(digits "012120200")⟩,
  ⟨1,2,(digits "212212002120020"),(digits "20202000")⟩,
  ⟨25,17,(digits "021212121021202"),(digits "12122202")⟩,
  ⟨1,3,(digits "122120021200202"),(digits "21212020")⟩,
  ⟨7,6,(digits "202021212121021"),(digits "012120200")⟩,
  ⟨1,2,(digits "202122120021200"),(digits "20202000")⟩,
  ⟨25,17,pulse,(digits "12122202")⟩]

theorem strip15_ok : Forward.inspect pulse (digits "12122202")
    strip15 (bits >>> 2310) 1556 (digits "121021202021212") (digits "12122202")=true := by
  decide +kernel

def strip16 : Forward.Track := [
  ⟨1,3,(digits "021221200212002"),(digits "21212020")⟩,
  ⟨7,6,(digits "212020212121210"),(digits "012120200")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "20202000")⟩,
  ⟨25,17,(digits "120202121212102"),(digits "12122202")⟩,
  ⟨1,3,(digits "020212212002120"),(digits "21212020")⟩,
  ⟨7,6,(digits "102120202121212"),(digits "012120200")⟩,
  ⟨1,2,(digits "120020212212002"),(digits "20202000")⟩,
  ⟨25,17,(digits "021202021212121"),(digits "12122202")⟩,
  ⟨1,3,(digits "200202122120021"),(digits "21212020")⟩,
  ⟨7,6,(digits "121021202021212"),(digits "012120200")⟩,
  ⟨5,3,(digits "202021212121021"),(digits "12002122020")⟩,
  ⟨5,6,(digits "212121021202021"),(digits "2021220212")⟩,
  ⟨5,4,(digits "021202021212121"),(digits "0200121212")⟩,
  ⟨1,2,(digits "200202122120021"),(digits "2020122012")⟩,
  ⟨7,8,(digits "121021202021212"),(digits "000202020")⟩,
  ⟨1,3,(digits "021200202122120"),(digits "12122202")⟩]

theorem strip16_ok : Forward.inspect (digits "021200202122120") (digits "12122202")
    strip16 (bits >>> 2478) 1668 pulse (digits "12122202")=true := by
  decide +kernel

def strip17 : Forward.Track := [
  ⟨7,5,(digits "212121021202021"),(digits "02021201212")⟩,
  ⟨5,5,(digits "021202021212121"),(digits "12121212202")⟩,
  ⟨1,3,(digits "200202122120021"),(digits "2120020200")⟩,
  ⟨7,6,(digits "121021202021212"),(digits "012120200")⟩,
  ⟨5,3,(digits "202021212121021"),(digits "12002122020")⟩,
  ⟨5,6,(digits "212121021202021"),(digits "2021220212")⟩,
  ⟨5,4,(digits "021202021212121"),(digits "0200121212")⟩,
  ⟨1,2,(digits "200202122120021"),(digits "2020122012")⟩,
  ⟨7,8,(digits "121021202021212"),(digits "000202020")⟩,
  ⟨1,3,(digits "021200202122120"),(digits "12122202")⟩,
  ⟨7,5,(digits "212121021202021"),(digits "02021201212")⟩,
  ⟨5,5,(digits "021202021212121"),(digits "12121212202")⟩,
  ⟨1,3,(digits "200202122120021"),(digits "2120020200")⟩,
  ⟨7,6,(digits "121021202021212"),(digits "012120200")⟩,
  ⟨1,2,(digits "021200202122120"),(digits "20202000")⟩,
  ⟨25,17,(digits "210212020212121"),(digits "12122202")⟩]

theorem strip17_ok : Forward.inspect (digits "210212020212121") (digits "12122202")
    strip17 (bits >>> 2610) 1759 (digits "021200202122120") (digits "12122202")=true := by
  decide +kernel

def strip18 : Forward.Track := [
  ⟨1,3,(digits "212002021221200"),(digits "21212020")⟩,
  ⟨7,6,(digits "121210212020212"),(digits "012120200")⟩,
  ⟨1,2,(digits "200212002021221"),(digits "20202000")⟩,
  ⟨25,17,(digits "212102120202121"),(digits "12122202")⟩,
  ⟨1,3,(digits "002120020212212"),(digits "21212020")⟩,
  ⟨7,6,(digits "121212102120202"),(digits "012120200")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "20202000")⟩,
  ⟨25,17,(digits "212121021202021"),(digits "12122202")⟩,
  ⟨5,6,(digits "021202021212121"),(digits "2220212")⟩,
  ⟨1,1,(digits "200202122120021"),(digits "0202002")⟩,
  ⟨7,6,(digits "121021202021212"),(digits "121212020")⟩,
  ⟨1,1,(digits "021200202122120"),(digits "12212001212")⟩,
  ⟨7,8,(digits "212121021202021"),(digits "020001212")⟩,
  ⟨1,2,(digits "120021200202122"),(digits "202020202")⟩,
  ⟨7,8,(digits "021212121021202"),(digits "00202020")⟩,
  ⟨1,3,(digits "122120021200202"),(digits "02001212")⟩]

theorem strip18_ok : Forward.inspect (digits "122120021200202") (digits "02001212")
    strip18 (bits >>> 2732) 1842 (digits "210212020212121") (digits "12122202")=true := by
  decide +kernel

def strip19 : Forward.Track := [
  ⟨7,5,(digits "202021212121021"),(digits "0212121212")⟩,
  ⟨5,5,(digits "212121021202021"),(digits "122120202")⟩,
  ⟨1,3,(digits "120021200202122"),(digits "201212020")⟩,
  ⟨7,6,(digits "021212121021202"),(digits "020202020")⟩,
  ⟨1,2,(digits "122120021200202"),(digits "212122202")⟩,
  ⟨25,17,(digits "212121210212020"),(digits "122021212")⟩,
  ⟨1,3,(digits "221200212002021"),(digits "20212212")⟩,
  ⟨7,6,pulse,(digits "021201212")⟩]

theorem strip19_ok : Forward.inspect pulse (digits "021201212")
    strip19 (bits >>> 2862) 1933 (digits "122120021200202") (digits "02001212")=true := by
  decide +kernel

def route : Forward.Track := (strip0++(strip1++(strip2++(strip3++(strip4++(strip5++(strip6++(strip7++(strip8++(strip9++(strip10++(strip11++(strip12++(strip13++(strip14++(strip15++(strip16++(strip17++(strip18++strip19)))))))))))))))))))

theorem checked : Forward.inspect pulse (marker true) route bits 0 pulse (marker true)=true :=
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
    (Forward.join strip11_ok
    (Forward.join strip12_ok
    (Forward.join strip13_ok
    (Forward.join strip14_ok
    (Forward.join strip15_ok
    (Forward.join strip16_ok
    (Forward.join strip17_ok
    (Forward.join strip18_ok
    strip19_ok)))))))))))))))))))

theorem active {x : Tape} {n i : Nat} (hn : 2≤n)
    (h : Primed x n pulse (15*i) (marker true)) (w : Window x n 2932 record) :
    Primed x (n+2932) pulse (15*(i+132)) (marker true) :=
  Stage.run hn checked rfl rfl h w

end FrontHigh

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage
