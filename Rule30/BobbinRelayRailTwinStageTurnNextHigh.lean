import Rule30.BobbinRelayRailTwinStageTurn

/-! Front trajectory with gain 160 and a retained speed marker. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 250000000
set_option maxRecDepth 16000

namespace NextHigh

def strip0 : Forward.Track := [
  ⟨1,2,(digits "021221200212002"),(digits "20212002")⟩,
  ⟨7,5,(digits "212020212121210"),(digits "02021200212")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "20212222012")⟩,
  ⟨25,19,(digits "120202121212102"),(digits "012200212")⟩,
  ⟨1,2,(digits "020212212002120"),(digits "202120202")⟩,
  ⟨7,5,(digits "102120202121212"),(digits "02021212202")⟩,
  ⟨1,2,(digits "120020212212002"),(digits "20212212122")⟩,
  ⟨25,19,(digits "021202021212121"),(digits "012201212")⟩,
  ⟨1,2,(digits "200202122120021"),(digits "20212002")⟩,
  ⟨7,5,(digits "121021202021212"),(digits "02021200212")⟩,
  ⟨1,2,(digits "021200202122120"),(digits "20212222012")⟩,
  ⟨25,19,(digits "210212020212121"),(digits "012200212")⟩,
  ⟨1,2,(digits "212002021221200"),(digits "202120202")⟩,
  ⟨7,5,(digits "121210212020212"),(digits "02021212202")⟩,
  ⟨1,2,(digits "200212002021221"),(digits "20212212122")⟩,
  ⟨25,19,(digits "212102120202121"),(digits "012201212")⟩]

theorem strip0_ok : Forward.inspect (digits "212102120202121") (digits "012201212")
    strip0 (nextBits >>> 0) 0 pulse (digits "012201212")=true := by
  decide +kernel

def strip1 : Forward.Track := [
  ⟨1,2,(digits "002120020212212"),(digits "20212002")⟩,
  ⟨7,5,(digits "121212102120202"),(digits "02021200212")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "20212222012")⟩,
  ⟨25,19,(digits "212121021202021"),(digits "012200212")⟩,
  ⟨1,2,(digits "120021200202122"),(digits "202120202")⟩,
  ⟨7,5,(digits "021212121021202"),(digits "02021212202")⟩,
  ⟨1,2,(digits "122120021200202"),(digits "20212212122")⟩,
  ⟨25,19,(digits "212121210212020"),(digits "012201212")⟩,
  ⟨5,3,(digits "210212020212121"),(digits "120121221212")⟩,
  ⟨5,6,pulse,(digits "2012122012")⟩,
  ⟨5,4,(digits "121210212020212"),(digits "020202120202")⟩,
  ⟨5,8,(digits "212020212121210"),(digits "1212121212")⟩,
  ⟨1,3,(digits "002021221200212"),(digits "02122120")⟩,
  ⟨7,7,(digits "210212020212121"),(digits "02002122")⟩,
  ⟨1,2,(digits "212002021221200"),(digits "20200202")⟩,
  ⟨7,8,(digits "121210212020212"),(digits "00212212")⟩]

theorem strip1_ok : Forward.inspect (digits "121210212020212") (digits "00212212")
    strip1 (nextBits >>> 168) 112 (digits "212102120202121") (digits "012201212")=true := by
  decide +kernel

def strip2 : Forward.Track := [
  ⟨1,3,(digits "200212002021221"),(digits "0202122")⟩,
  ⟨7,5,(digits "212121210212020"),(digits "021221212")⟩,
  ⟨5,5,(digits "210212020212121"),(digits "122020212")⟩,
  ⟨1,3,(digits "212002021221200"),(digits "202121212")⟩,
  ⟨7,6,(digits "121210212020212"),(digits "0212002122")⟩,
  ⟨5,3,(digits "212020212121210"),(digits "121212120121")⟩,
  ⟨5,6,(digits "212121210212020"),(digits "20202120202")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "122201212020")⟩,
  ⟨25,20,(digits "121212102120202"),(digits "122020212")⟩,
  ⟨1,3,(digits "212002120020212"),(digits "202121212")⟩,
  ⟨7,6,(digits "202121212102120"),(digits "0212002122")⟩,
  ⟨5,3,(digits "212102120202121"),(digits "121212120121")⟩,
  ⟨5,6,(digits "120202121212102"),(digits "20202120202")⟩,
  ⟨5,4,(digits "121212102120202"),(digits "02002122020")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "2020020200")⟩,
  ⟨7,8,(digits "202121212102120"),(digits "002122120")⟩]

theorem strip2_ok : Forward.inspect (digits "202121212102120") (digits "002122120")
    strip2 (nextBits >>> 304) 209 (digits "121210212020212") (digits "00212212")=true := by
  decide +kernel

def strip3 : Forward.Track := [
  ⟨1,3,(digits "212212002120020"),(digits "02021222")⟩,
  ⟨7,5,(digits "120202121212102"),(digits "021221212")⟩,
  ⟨5,5,(digits "121212102120202"),(digits "122020212")⟩,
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
  ⟨25,17,(digits "120202121212102"),(digits "1220202122")⟩,
  ⟨1,3,(digits "020212212002120"),(digits "202121212")⟩]

theorem strip3_ok : Forward.inspect (digits "020212212002120") (digits "202121212")
    strip3 (nextBits >>> 424) 294 (digits "202121212102120") (digits "002122120")=true := by
  decide +kernel

def strip4 : Forward.Track := [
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
  ⟨5,6,(digits "120202121212102"),(digits "2121221212")⟩,
  ⟨5,4,(digits "121212102120202"),(digits "0200202020")⟩,
  ⟨5,5,(digits "102120202121212"),(digits "012120002")⟩,
  ⟨1,2,(digits "120020212212002"),(digits "202020200")⟩,
  ⟨7,5,(digits "212102120202121"),(digits "0202122120")⟩]

theorem strip4_ok : Forward.inspect (digits "212102120202121") (digits "0202122120")
    strip4 (nextBits >>> 572) 394 (digits "020212212002120") (digits "202121212")=true := by
  decide +kernel

def strip5 : Forward.Track := [
  ⟨1,2,(digits "002120020212212"),(digits "20212201212")⟩,
  ⟨25,19,(digits "121021202021212"),(digits "012200021")⟩,
  ⟨5,3,(digits "202021212121021"),(digits "120121212122")⟩,
  ⟨5,6,(digits "212121021202021"),(digits "20121221212")⟩,
  ⟨5,4,(digits "021202021212121"),(digits "020202120121")⟩,
  ⟨1,2,(digits "200202122120021"),(digits "202121212201")⟩,
  ⟨7,8,(digits "121021202021212"),(digits "0020212002")⟩,
  ⟨1,3,(digits "021200202122120"),(digits "0200212020")⟩,
  ⟨25,20,(digits "210212020212121"),(digits "0020202")⟩,
  ⟨1,2,(digits "212002021221200"),(digits "2001212")⟩,
  ⟨25,17,(digits "102120202121212"),(digits "1220202")⟩,
  ⟨1,3,(digits "120020212212002"),(digits "2021212")⟩,
  ⟨7,6,(digits "212102120202121"),(digits "0212002")⟩,
  ⟨1,2,(digits "002120020212212"),(digits "2122220")⟩,
  ⟨25,17,(digits "121021202021212"),(digits "12202021")⟩,
  ⟨1,3,(digits "021200202122120"),(digits "202121212")⟩]

theorem strip5_ok : Forward.inspect (digits "021200202122120") (digits "202121212")
    strip5 (nextBits >>> 728) 497 (digits "212102120202121") (digits "0202122120")=true := by
  decide +kernel

def strip6 : Forward.Track := [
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
  ⟨7,6,(digits "202021212121021"),(digits "0212002122")⟩,
  ⟨1,2,(digits "202122120021200"),(digits "2122220122")⟩,
  ⟨25,17,pulse,(digits "1220202122")⟩,
  ⟨1,3,(digits "021221200212002"),(digits "202121212")⟩]

theorem strip6_ok : Forward.inspect (digits "021221200212002") (digits "202121212")
    strip6 (nextBits >>> 896) 614 (digits "021200202122120") (digits "202121212")=true := by
  decide +kernel

def strip7 : Forward.Track := [
  ⟨7,6,(digits "212020212121210"),(digits "0212002122")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "2122220122")⟩,
  ⟨25,17,(digits "120202121212102"),(digits "1220202122")⟩,
  ⟨5,6,(digits "121212102120202"),(digits "2121221212")⟩,
  ⟨1,1,(digits "212002120020212"),(digits "02020212212")⟩,
  ⟨7,6,(digits "202121212102120"),(digits "12121200012")⟩,
  ⟨1,1,(digits "212212002120020"),(digits "12212000002")⟩,
  ⟨7,8,(digits "120202121212102"),(digits "0200121212")⟩,
  ⟨1,2,(digits "020212212002120"),(digits "2020122012")⟩,
  ⟨7,8,(digits "102120202121212"),(digits "000202020")⟩,
  ⟨1,3,(digits "120020212212002"),(digits "12122202")⟩,
  ⟨7,5,(digits "212102120202121"),(digits "02021201212")⟩,
  ⟨5,5,(digits "120202121212102"),(digits "12121212202")⟩,
  ⟨1,3,(digits "020212212002120"),(digits "2120020200")⟩,
  ⟨7,6,(digits "102120202121212"),(digits "012120200")⟩,
  ⟨1,2,(digits "120020212212002"),(digits "20202000")⟩]

theorem strip7_ok : Forward.inspect (digits "120020212212002") (digits "20202000")
    strip7 (nextBits >>> 1064) 726 (digits "021221200212002") (digits "202121212")=true := by
  decide +kernel

def strip8 : Forward.Track := [
  ⟨25,17,(digits "021202021212121"),(digits "12122202")⟩,
  ⟨1,3,(digits "200202122120021"),(digits "21212020")⟩,
  ⟨7,6,(digits "121021202021212"),(digits "012120200")⟩,
  ⟨1,2,(digits "021200202122120"),(digits "20202000")⟩,
  ⟨25,17,(digits "210212020212121"),(digits "12122202")⟩,
  ⟨5,6,pulse,(digits "2220212")⟩,
  ⟨5,6,(digits "121210212020212"),(digits "2121212")⟩,
  ⟨5,4,(digits "212020212121210"),(digits "02002122")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "121221212")⟩,
  ⟨7,6,(digits "210212020212121"),(digits "1212201220")⟩,
  ⟨1,3,(digits "212002021221200"),(digits "020201222")⟩,
  ⟨25,19,(digits "102120202121212"),(digits "2220122")⟩,
  ⟨5,6,(digits "202121212102120"),(digits "212002")⟩,
  ⟨5,4,(digits "212102120202121"),(digits "02000202")⟩,
  ⟨5,5,(digits "120202121212102"),(digits "012121212")⟩,
  ⟨1,2,(digits "020212212002120"),(digits "202020202")⟩]

theorem strip8_ok : Forward.inspect (digits "020212212002120") (digits "202020202")
    strip8 (nextBits >>> 1180) 807 (digits "120020212212002") (digits "20202000")=true := by
  decide +kernel

def strip9 : Forward.Track := [
  ⟨7,5,(digits "102120202121212"),(digits "0202122120")⟩,
  ⟨1,2,(digits "120020212212002"),(digits "20212201212")⟩,
  ⟨7,8,(digits "212102120202121"),(digits "00212212")⟩,
  ⟨1,3,(digits "002120020212212"),(digits "0202122")⟩,
  ⟨7,5,(digits "121212102120202"),(digits "021221212")⟩,
  ⟨5,5,(digits "102120202121212"),(digits "122020212")⟩,
  ⟨1,3,(digits "120020212212002"),(digits "202121212")⟩,
  ⟨7,6,(digits "212102120202121"),(digits "0212002122")⟩,
  ⟨1,2,(digits "002120020212212"),(digits "2122220122")⟩,
  ⟨25,17,(digits "121021202021212"),(digits "1220202122")⟩,
  ⟨1,3,(digits "021200202122120"),(digits "202121212")⟩,
  ⟨7,6,(digits "212121021202021"),(digits "0212002122")⟩,
  ⟨1,2,(digits "120021200202122"),(digits "2122220122")⟩,
  ⟨25,17,(digits "121210212020212"),(digits "1220202122")⟩,
  ⟨1,3,(digits "200212002021221"),(digits "202121212")⟩,
  ⟨7,6,(digits "212121210212020"),(digits "0212002122")⟩]

theorem strip9_ok : Forward.inspect (digits "212121210212020") (digits "0212002122")
    strip9 (nextBits >>> 1336) 915 (digits "020212212002120") (digits "202020202")=true := by
  decide +kernel

def strip10 : Forward.Track := [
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
  ⟨25,17,(digits "120202121212102"),(digits "1220202122")⟩,
  ⟨1,3,(digits "020212212002120"),(digits "202121212")⟩,
  ⟨7,6,(digits "102120202121212"),(digits "0212002122")⟩]

theorem strip10_ok : Forward.inspect (digits "102120202121212") (digits "0212002122")
    strip10 (nextBits >>> 1472) 1008 (digits "212121210212020") (digits "0212002122")=true := by
  decide +kernel

def strip11 : Forward.Track := [
  ⟨1,2,(digits "120020212212002"),(digits "2122220122")⟩,
  ⟨25,17,(digits "021202021212121"),(digits "1220202122")⟩,
  ⟨5,6,(digits "021212121021202"),(digits "2121221212")⟩,
  ⟨5,4,(digits "121021202021212"),(digits "0200202020")⟩,
  ⟨5,5,(digits "202021212121021"),(digits "012120002")⟩,
  ⟨5,3,(digits "212121021202021"),(digits "120021221212")⟩,
  ⟨5,6,(digits "021202021212121"),(digits "20212201212")⟩,
  ⟨5,4,(digits "021212121021202"),(digits "02001212002")⟩,
  ⟨1,2,(digits "122120021200202"),(digits "20201220200")⟩,
  ⟨7,8,(digits "202021212121021"),(digits "0002021212")⟩,
  ⟨1,3,(digits "202122120021200"),(digits "12122120")⟩,
  ⟨7,5,(digits "021202021212121"),(digits "0202121212")⟩,
  ⟨5,5,(digits "021212121021202"),(digits "121212000")⟩,
  ⟨5,6,(digits "121021202021212"),(digits "222021212")⟩,
  ⟨5,6,(digits "202021212121021"),(digits "2121212")⟩,
  ⟨5,4,(digits "212121021202021"),(digits "02002122")⟩]

theorem strip11_ok : Forward.inspect (digits "212121021202021") (digits "02002122")
    strip11 (nextBits >>> 1640) 1120 (digits "102120202121212") (digits "0212002122")=true := by
  decide +kernel

def strip12 : Forward.Track := [
  ⟨1,2,(digits "120021200202122"),(digits "121221212")⟩,
  ⟨7,6,(digits "021212121021202"),(digits "1212201220")⟩,
  ⟨1,3,(digits "122120021200202"),(digits "020201222")⟩,
  ⟨7,7,(digits "202021212121021"),(digits "020201220")⟩,
  ⟨1,2,(digits "202122120021200"),(digits "2021201212")⟩,
  ⟨7,8,(digits "021202021212121"),(digits "00202020")⟩,
  ⟨1,3,(digits "200202122120021"),(digits "02001212")⟩,
  ⟨7,5,(digits "121021202021212"),(digits "0212121212")⟩,
  ⟨5,5,(digits "202021212121021"),(digits "122120202")⟩,
  ⟨1,3,(digits "202122120021200"),(digits "201212020")⟩,
  ⟨7,6,(digits "021202021212121"),(digits "020202020")⟩,
  ⟨1,2,(digits "200202122120021"),(digits "212122202")⟩,
  ⟨25,17,(digits "212020212121210"),(digits "122021212")⟩,
  ⟨1,3,(digits "002021221200212"),(digits "20212212")⟩,
  ⟨7,6,(digits "210212020212121"),(digits "021201212")⟩,
  ⟨1,2,(digits "212002021221200"),(digits "21222120")⟩]

theorem strip12_ok : Forward.inspect (digits "212002021221200") (digits "21222120")
    strip12 (nextBits >>> 1764) 1206 (digits "212121021202021") (digits "02002122")=true := by
  decide +kernel

def strip13 : Forward.Track := [
  ⟨25,17,(digits "102120202121212"),(digits "12202021")⟩,
  ⟨1,3,(digits "120020212212002"),(digits "202121212")⟩,
  ⟨7,6,(digits "212102120202121"),(digits "0212002122")⟩,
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
  ⟨1,2,(digits "212212002120020"),(digits "2122220122")⟩]

theorem strip13_ok : Forward.inspect (digits "212212002120020") (digits "2122220122")
    strip13 (nextBits >>> 1876) 1286 (digits "212002021221200") (digits "21222120")=true := by
  decide +kernel

def strip14 : Forward.Track := [
  ⟨25,17,(digits "021212121021202"),(digits "1220202122")⟩,
  ⟨1,3,(digits "122120021200202"),(digits "202121212")⟩,
  ⟨7,6,(digits "202021212121021"),(digits "0212002122")⟩,
  ⟨1,2,(digits "202122120021200"),(digits "2122220122")⟩,
  ⟨25,17,pulse,(digits "1220202122")⟩,
  ⟨5,6,(digits "121210212020212"),(digits "2121221212")⟩,
  ⟨5,4,(digits "212020212121210"),(digits "0200202020")⟩,
  ⟨5,5,(digits "212121210212020"),(digits "012120002")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "202020200")⟩,
  ⟨7,5,pulse,(digits "0202122120")⟩,
  ⟨1,2,(digits "021221200212002"),(digits "20212201212")⟩,
  ⟨7,8,(digits "212020212121210"),(digits "00212212")⟩,
  ⟨1,3,(digits "002021221200212"),(digits "0202122")⟩,
  ⟨7,5,(digits "210212020212121"),(digits "021221212")⟩,
  ⟨5,5,pulse,(digits "122020212")⟩,
  ⟨1,3,(digits "021221200212002"),(digits "202121212")⟩]

theorem strip14_ok : Forward.inspect (digits "021221200212002") (digits "202121212")
    strip14 (nextBits >>> 2044) 1398 (digits "212212002120020") (digits "2122220122")=true := by
  decide +kernel

def strip15 : Forward.Track := [
  ⟨7,6,(digits "212020212121210"),(digits "0212002122")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "2122220122")⟩,
  ⟨25,17,(digits "120202121212102"),(digits "1220202122")⟩,
  ⟨1,3,(digits "020212212002120"),(digits "202121212")⟩,
  ⟨7,6,(digits "102120202121212"),(digits "0212002122")⟩,
  ⟨1,2,(digits "120020212212002"),(digits "2122220122")⟩,
  ⟨7,5,(digits "212102120202121"),(digits "020021221212")⟩,
  ⟨1,2,(digits "002120020212212"),(digits "202002020202")⟩,
  ⟨7,8,(digits "121212102120202"),(digits "00212212012")⟩,
  ⟨1,3,(digits "212002120020212"),(digits "0202122212")⟩,
  ⟨7,5,(digits "202121212102120"),(digits "021221212121")⟩,
  ⟨5,5,(digits "212102120202121"),(digits "122020212012")⟩,
  ⟨1,3,(digits "002120020212212"),(digits "20212121220")⟩,
  ⟨7,6,(digits "121212102120202"),(digits "021200212212")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "212222012212")⟩,
  ⟨25,17,(digits "212121021202021"),(digits "122020212221")⟩]

theorem strip15_ok : Forward.inspect (digits "212121021202021") (digits "122020212221")
    strip15 (nextBits >>> 2180) 1491 (digits "021221200212002") (digits "202121212")=true := by
  decide +kernel

def strip16 : Forward.Track := [
  ⟨1,3,(digits "120021200202122"),(digits "202121212121")⟩,
  ⟨7,6,(digits "021212121021202"),(digits "021200212212")⟩,
  ⟨1,2,(digits "122120021200202"),(digits "212222012212")⟩,
  ⟨25,17,(digits "212121210212020"),(digits "122020212221")⟩,
  ⟨1,3,(digits "221200212002021"),(digits "202121212121")⟩,
  ⟨7,6,pulse,(digits "021200212212")⟩,
  ⟨1,2,(digits "021221200212002"),(digits "212222012212")⟩,
  ⟨25,17,(digits "202121212102120"),(digits "122020212221")⟩,
  ⟨1,3,(digits "212212002120020"),(digits "202121212121")⟩,
  ⟨7,6,(digits "120202121212102"),(digits "021200212212")⟩,
  ⟨1,2,(digits "020212212002120"),(digits "212222012212")⟩,
  ⟨25,17,(digits "202021212121021"),(digits "122020212221")⟩,
  ⟨1,3,(digits "202122120021200"),(digits "202121212121")⟩,
  ⟨7,6,(digits "021202021212121"),(digits "021200212212")⟩,
  ⟨1,2,(digits "200202122120021"),(digits "212222012212")⟩,
  ⟨25,17,(digits "212020212121210"),(digits "122020212221")⟩]

theorem strip16_ok : Forward.inspect (digits "212020212121210") (digits "122020212221")
    strip16 (nextBits >>> 2316) 1583 (digits "212121021202021") (digits "122020212221")=true := by
  decide +kernel

def strip17 : Forward.Track := [
  ⟨1,3,(digits "002021221200212"),(digits "202121212121")⟩,
  ⟨7,6,(digits "210212020212121"),(digits "021200212212")⟩,
  ⟨1,2,(digits "212002021221200"),(digits "212222012212")⟩,
  ⟨25,17,(digits "102120202121212"),(digits "122020212221")⟩,
  ⟨1,3,(digits "120020212212002"),(digits "202121212121")⟩,
  ⟨7,6,(digits "212102120202121"),(digits "021200212212")⟩,
  ⟨1,2,(digits "002120020212212"),(digits "212222012212")⟩,
  ⟨25,17,(digits "121021202021212"),(digits "122020212221")⟩,
  ⟨1,3,(digits "021200202122120"),(digits "202121212121")⟩,
  ⟨7,6,(digits "212121021202021"),(digits "021200212212")⟩,
  ⟨1,2,(digits "120021200202122"),(digits "212222012212")⟩,
  ⟨25,17,(digits "121210212020212"),(digits "122020212221")⟩,
  ⟨1,3,(digits "200212002021221"),(digits "202121212121")⟩,
  ⟨7,6,(digits "212121210212020"),(digits "021200212212")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "212222012212")⟩,
  ⟨25,17,(digits "121212102120202"),(digits "122020212221")⟩]

theorem strip17_ok : Forward.inspect (digits "121212102120202") (digits "122020212221")
    strip17 (nextBits >>> 2484) 1695 (digits "212020212121210") (digits "122020212221")=true := by
  decide +kernel

def strip18 : Forward.Track := [
  ⟨1,3,(digits "212002120020212"),(digits "202121212121")⟩,
  ⟨25,20,(digits "212121021202021"),(digits "0202020202")⟩,
  ⟨1,2,(digits "120021200202122"),(digits "2021212220")⟩,
  ⟨7,8,(digits "021212121021202"),(digits "002021212")⟩,
  ⟨1,3,(digits "122120021200202"),(digits "02002122")⟩,
  ⟨25,20,(digits "212121210212020"),(digits "00202")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "20012")⟩,
  ⟨7,5,pulse,(digits "02020122")⟩,
  ⟨5,8,(digits "121210212020212"),(digits "12121212")⟩,
  ⟨5,6,(digits "212020212121210"),(digits "2020212")⟩,
  ⟨5,4,(digits "212121210212020"),(digits "02002122")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "20200202")⟩,
  ⟨7,8,pulse,(digits "00212212")⟩,
  ⟨1,3,(digits "021221200212002"),(digits "0202122")⟩,
  ⟨7,5,(digits "212020212121210"),(digits "021221212")⟩,
  ⟨5,5,(digits "212121210212020"),(digits "122020212")⟩]

theorem strip18_ok : Forward.inspect (digits "212121210212020") (digits "122020212")
    strip18 (nextBits >>> 2652) 1807 (digits "121212102120202") (digits "122020212221")=true := by
  decide +kernel

def strip19 : Forward.Track := [
  ⟨5,6,(digits "210212020212121"),(digits "21212212")⟩,
  ⟨5,4,pulse,(digits "0200202020")⟩,
  ⟨5,5,(digits "121210212020212"),(digits "012120002")⟩,
  ⟨1,2,(digits "200212002021221"),(digits "202020200")⟩,
  ⟨7,5,(digits "212121210212020"),(digits "0202122120")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "20212201212")⟩,
  ⟨25,19,(digits "121212102120202"),(digits "012200021")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "20212121212")⟩,
  ⟨7,5,(digits "202121212102120"),(digits "02021200202")⟩,
  ⟨1,2,(digits "212212002120020"),(digits "202122220212")⟩,
  ⟨25,19,(digits "021212121021202"),(digits "012201212")⟩,
  ⟨1,2,(digits "122120021200202"),(digits "20212002")⟩,
  ⟨7,5,(digits "202021212121021"),(digits "02021200212")⟩,
  ⟨1,2,(digits "202122120021200"),(digits "20212222012")⟩,
  ⟨25,19,pulse,(digits "012200212")⟩,
  ⟨1,2,(digits "021221200212002"),(digits "202120202")⟩]

theorem strip19_ok : Forward.inspect (digits "021221200212002") (digits "202120202")
    strip19 (nextBits >>> 2788) 1911 (digits "212121210212020") (digits "122020212")=true := by
  decide +kernel

def strip20 : Forward.Track := [
  ⟨7,5,(digits "212020212121210"),(digits "02021212202")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "20212212122")⟩,
  ⟨25,19,(digits "120202121212102"),(digits "012201212")⟩,
  ⟨1,2,(digits "020212212002120"),(digits "20212002")⟩,
  ⟨7,5,(digits "102120202121212"),(digits "02021200212")⟩,
  ⟨1,2,(digits "120020212212002"),(digits "20212222012")⟩,
  ⟨25,19,(digits "021202021212121"),(digits "012200212")⟩,
  ⟨1,2,(digits "200202122120021"),(digits "202120202")⟩,
  ⟨7,5,(digits "121021202021212"),(digits "02021212202")⟩,
  ⟨1,2,(digits "021200202122120"),(digits "20212212122")⟩,
  ⟨25,19,(digits "210212020212121"),(digits "012201212")⟩,
  ⟨1,2,(digits "212002021221200"),(digits "20212002")⟩,
  ⟨7,5,(digits "121210212020212"),(digits "02021200212")⟩,
  ⟨1,2,(digits "200212002021221"),(digits "20212222012")⟩,
  ⟨25,19,(digits "212102120202121"),(digits "012200212")⟩,
  ⟨5,3,(digits "120202121212102"),(digits "12012121212")⟩]

theorem strip20_ok : Forward.inspect (digits "120202121212102") (digits "12012121212")
    strip20 (nextBits >>> 2938) 2012 (digits "021221200212002") (digits "202120202")=true := by
  decide +kernel

def strip21 : Forward.Track := [
  ⟨5,6,(digits "121212102120202"),(digits "20121221212")⟩,
  ⟨5,4,(digits "102120202121212"),(digits "020202120121")⟩,
  ⟨5,8,(digits "202121212102120"),(digits "1212120202")⟩,
  ⟨5,6,(digits "212102120202121"),(digits "2020202020")⟩,
  ⟨5,4,(digits "120202121212102"),(digits "0200212002")⟩,
  ⟨1,2,(digits "020212212002120"),(digits "20200212020")⟩,
  ⟨7,8,(digits "102120202121212"),(digits "0021221212")⟩,
  ⟨1,3,(digits "120020212212002"),(digits "020212212")⟩,
  ⟨25,20,(digits "021202021212121"),(digits "002020")⟩,
  ⟨1,2,(digits "200202122120021"),(digits "2001212")⟩,
  ⟨7,5,(digits "121021202021212"),(digits "020201220")⟩,
  ⟨1,2,(digits "021200202122120"),(digits "2021201212")⟩,
  ⟨7,8,(digits "212121021202021"),(digits "00202020")⟩,
  ⟨1,3,(digits "120021200202122"),(digits "02001212")⟩,
  ⟨7,5,(digits "021212121021202"),(digits "0212121212")⟩,
  ⟨1,3,(digits "122120021200202"),(digits "202020202")⟩]

theorem strip21_ok : Forward.inspect (digits "122120021200202") (digits "202020202")
    strip21 (nextBits >>> 3110) 2125 (digits "120202121212102") (digits "12012121212")=true := by
  decide +kernel

def strip22 : Forward.Track := [
  ⟨7,6,(digits "202021212121021"),(digits "020002020")⟩,
  ⟨5,5,(digits "212121021202021"),(digits "012121212")⟩,
  ⟨5,3,(digits "021202021212121"),(digits "12002121212")⟩,
  ⟨5,6,(digits "021212121021202"),(digits "2021221212")⟩,
  ⟨1,2,(digits "122120021200202"),(digits "12212121212")⟩,
  ⟨7,8,(digits "202021212121021"),(digits "0202121222")⟩,
  ⟨1,2,(digits "202122120021200"),(digits "2021221212")⟩,
  ⟨25,19,pulse,(digits "01220121")⟩,
  ⟨1,2,(digits "021221200212002"),(digits "20212002")⟩,
  ⟨7,5,(digits "212020212121210"),(digits "02021200212")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "20212222012")⟩,
  ⟨7,8,(digits "210212020212121"),(digits "002020202")⟩,
  ⟨1,3,(digits "212002021221200"),(digits "02001212")⟩,
  ⟨7,5,(digits "121210212020212"),(digits "0212121212")⟩,
  ⟨1,3,(digits "200212002021221"),(digits "202020202")⟩,
  ⟨7,6,(digits "212121210212020"),(digits "020002020")⟩]

theorem strip22_ok : Forward.inspect (digits "212121210212020") (digits "020002020")
    strip22 (nextBits >>> 3226) 2214 (digits "122120021200202") (digits "202020202")=true := by
  decide +kernel

def strip23 : Forward.Track := [
  ⟨5,5,(digits "210212020212121"),(digits "012121212")⟩,
  ⟨5,3,pulse,(digits "12002121212")⟩,
  ⟨5,6,(digits "121210212020212"),(digits "2021221212")⟩,
  ⟨1,2,(digits "200212002021221"),(digits "12212121212")⟩,
  ⟨7,8,(digits "212121210212020"),(digits "0202121222")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "2021221212")⟩,
  ⟨25,19,(digits "121212102120202"),(digits "01220121")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "20212002")⟩,
  ⟨7,5,(digits "202121212102120"),(digits "02021200212")⟩,
  ⟨1,2,(digits "212212002120020"),(digits "20212222012")⟩,
  ⟨25,19,(digits "021212121021202"),(digits "012200212")⟩,
  ⟨1,2,(digits "122120021200202"),(digits "202120202")⟩,
  ⟨7,5,(digits "202021212121021"),(digits "02021212202")⟩,
  ⟨1,2,(digits "202122120021200"),(digits "20212212122")⟩,
  ⟨25,19,pulse,(digits "012201212")⟩]

theorem strip23_ok : Forward.inspect pulse (digits "012201212")
    strip23 (nextBits >>> 3346) 2299 (digits "212121210212020") (digits "020002020")=true := by
  decide +kernel

def route : Forward.Track := (strip0++(strip1++(strip2++(strip3++(strip4++(strip5++(strip6++(strip7++(strip8++(strip9++(strip10++(strip11++(strip12++(strip13++(strip14++(strip15++(strip16++(strip17++(strip18++(strip19++(strip20++(strip21++(strip22++strip23)))))))))))))))))))))))

theorem checked : Forward.inspect pulse (lead true) route nextBits 0 pulse (lead true)=true :=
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
    (Forward.join strip19_ok
    (Forward.join strip20_ok
    (Forward.join strip21_ok
    (Forward.join strip22_ok
    strip23_ok)))))))))))))))))))))))

theorem active {x : Tape} {n i : Nat} (hn : 2≤n)
    (h : Primed x n pulse (15*i) (lead true)) (w : Window x n 3493 after) :
    Primed x (n+3493) pulse (15*(i+160)) (lead true) :=
  advance hn checked rfl rfl h w

end NextHigh

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn
