import Rule30.BobbinRelayRailTwinAdvance

/-! Forward endpoint certificate for record 1. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 250000000
set_option maxRecDepth 16000

namespace Front1

def strip0 : Forward.Track := [
  ⟨1,2,(digits "021221200212002"),(digits "2")⟩,
  ⟨25,17,(digits "202121212102120"),(digits "1")⟩,
  ⟨1,3,(digits "212212002120020"),(digits "2")⟩,
  ⟨7,6,(digits "120202121212102"),[cold]⟩,
  ⟨1,2,(digits "020212212002120"),(digits "2")⟩,
  ⟨25,17,(digits "202021212121021"),(digits "1")⟩,
  ⟨1,3,(digits "202122120021200"),(digits "2")⟩,
  ⟨7,6,(digits "021202021212121"),[cold]⟩,
  ⟨1,2,(digits "200202122120021"),(digits "2")⟩,
  ⟨25,17,(digits "212020212121210"),(digits "1")⟩,
  ⟨5,6,(digits "212121210212020"),(digits "2")⟩,
  ⟨1,1,(digits "221200212002021"),(digits "02")⟩,
  ⟨7,6,pulse,(digits "1212")⟩,
  ⟨1,1,(digits "021221200212002"),(digits "1221")⟩,
  ⟨25,20,(digits "202121212102120"),(digits "122")⟩,
  ⟨5,6,(digits "212102120202121"),(digits "2")⟩]

theorem strip0_ok : Forward.inspect (digits "212102120202121") (digits "2")
    strip0 (bits 1 >>> 0) 0 pulse [cold]=true := by
  decide +kernel

def strip1 : Forward.Track := [
  ⟨1,1,(digits "002120020212212"),(digits "02")⟩,
  ⟨7,6,(digits "121212102120202"),(digits "1212")⟩,
  ⟨5,5,(digits "102120202121212"),(digits "1212")⟩,
  ⟨1,3,(digits "120020212212002"),(digits "02")⟩,
  ⟨25,19,(digits "021202021212121"),(digits "2")⟩,
  ⟨1,1,(digits "200202122120021"),(digits "02")⟩,
  ⟨7,6,(digits "121021202021212"),(digits "1212")⟩,
  ⟨1,1,(digits "021200202122120"),(digits "1221")⟩,
  ⟨25,20,(digits "210212020212121"),(digits "122")⟩,
  ⟨5,6,pulse,(digits "2")⟩,
  ⟨1,1,(digits "021221200212002"),(digits "02")⟩,
  ⟨7,6,(digits "212020212121210"),(digits "1212")⟩,
  ⟨5,5,(digits "212121210212020"),(digits "1212")⟩,
  ⟨1,3,(digits "221200212002021"),(digits "02")⟩,
  ⟨25,19,(digits "121212102120202"),(digits "2")⟩,
  ⟨1,1,(digits "212002120020212"),(digits "02")⟩]

theorem strip1_ok : Forward.inspect (digits "212002120020212") (digits "02")
    strip1 (bits 1 >>> 170) 115 (digits "212102120202121") (digits "2")=true := by
  decide +kernel

def strip2 : Forward.Track := [
  ⟨7,6,(digits "202121212102120"),(digits "1212")⟩,
  ⟨1,1,(digits "212212002120020"),(digits "1221")⟩,
  ⟨25,20,(digits "021212121021202"),(digits "122")⟩,
  ⟨1,3,(digits "122120021200202"),(digits "20")⟩,
  ⟨7,6,(digits "202021212121021"),[cold]⟩,
  ⟨1,2,(digits "202122120021200"),(digits "2")⟩,
  ⟨7,5,(digits "021202021212121"),(digits "020")⟩,
  ⟨1,2,(digits "200202122120021"),(digits "202")⟩,
  ⟨25,19,(digits "212020212121210"),(digits "01")⟩,
  ⟨5,3,(digits "212121210212020"),(digits "120")⟩,
  ⟨5,6,(digits "210212020212121"),(digits "20")⟩,
  ⟨5,4,pulse,(digits "020")⟩,
  ⟨1,2,(digits "021221200212002"),(digits "202")⟩,
  ⟨25,19,(digits "202121212102120"),(digits "01")⟩,
  ⟨1,2,(digits "212212002120020"),(digits "202")⟩,
  ⟨7,5,(digits "120202121212102"),(digits "0202")⟩]

theorem strip2_ok : Forward.inspect (digits "120202121212102") (digits "0202")
    strip2 (bits 1 >>> 320) 218 (digits "212002120020212") (digits "02")=true := by
  decide +kernel

def strip3 : Forward.Track := [
  ⟨1,2,(digits "020212212002120"),(digits "2021")⟩,
  ⟨25,19,(digits "202021212121021"),(digits "01")⟩,
  ⟨1,2,(digits "202122120021200"),(digits "202")⟩,
  ⟨7,5,(digits "021202021212121"),(digits "0202")⟩,
  ⟨1,2,(digits "200202122120021"),(digits "2021")⟩,
  ⟨25,19,(digits "212020212121210"),(digits "01")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "202")⟩,
  ⟨7,5,(digits "210212020212121"),(digits "0202")⟩,
  ⟨1,2,(digits "212002021221200"),(digits "2021")⟩,
  ⟨25,19,(digits "102120202121212"),(digits "01")⟩,
  ⟨1,2,(digits "120020212212002"),(digits "202")⟩,
  ⟨25,17,(digits "021202021212121"),(digits "121")⟩,
  ⟨1,3,(digits "200202122120021"),(digits "212")⟩,
  ⟨7,6,(digits "121021202021212"),(digits "0121")⟩,
  ⟨1,2,(digits "021200202122120"),(digits "2020")⟩,
  ⟨25,17,(digits "210212020212121"),(digits "1212")⟩]

theorem strip3_ok : Forward.inspect (digits "210212020212121") (digits "1212")
    strip3 (bits 1 >>> 476) 323 (digits "120202121212102") (digits "0202")=true := by
  decide +kernel

def strip4 : Forward.Track := [
  ⟨1,3,(digits "212002021221200"),(digits "212")⟩,
  ⟨7,6,(digits "121210212020212"),(digits "0121")⟩,
  ⟨1,2,(digits "200212002021221"),(digits "2020")⟩,
  ⟨25,17,(digits "212102120202121"),(digits "1212")⟩,
  ⟨5,6,(digits "120202121212102"),(digits "22")⟩,
  ⟨1,1,(digits "020212212002120"),(digits "02")⟩,
  ⟨7,6,(digits "102120202121212"),(digits "1212")⟩,
  ⟨1,1,(digits "120020212212002"),(digits "1221")⟩,
  ⟨25,20,(digits "021202021212121"),(digits "122")⟩,
  ⟨5,6,(digits "021212121021202"),(digits "2")⟩,
  ⟨1,1,(digits "122120021200202"),(digits "02")⟩,
  ⟨7,6,(digits "202021212121021"),(digits "1212")⟩,
  ⟨5,5,(digits "212121021202021"),(digits "1212")⟩,
  ⟨1,3,(digits "120021200202122"),(digits "02")⟩,
  ⟨25,19,(digits "121210212020212"),(digits "2")⟩,
  ⟨1,1,(digits "200212002021221"),(digits "02")⟩]

theorem strip4_ok : Forward.inspect (digits "200212002021221") (digits "02")
    strip4 (bits 1 >>> 662) 447 (digits "210212020212121") (digits "1212")=true := by
  decide +kernel

def strip5 : Forward.Track := [
  ⟨7,6,(digits "212121210212020"),(digits "1212")⟩,
  ⟨1,1,(digits "221200212002021"),(digits "1221")⟩,
  ⟨25,20,(digits "121212102120202"),(digits "122")⟩,
  ⟨1,3,(digits "212002120020212"),(digits "20")⟩,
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
  ⟨5,5,pulse,(digits "1212")⟩]

theorem strip5_ok : Forward.inspect pulse (digits "1212")
    strip5 (bits 1 >>> 812) 550 (digits "200212002021221") (digits "02")=true := by
  decide +kernel

def strip6 : Forward.Track := [
  ⟨1,3,(digits "021221200212002"),(digits "02")⟩,
  ⟨7,7,(digits "212020212121210"),(digits "020")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "202")⟩,
  ⟨25,19,(digits "120202121212102"),(digits "01")⟩,
  ⟨1,2,(digits "020212212002120"),(digits "202")⟩,
  ⟨7,5,(digits "102120202121212"),(digits "0202")⟩,
  ⟨1,2,(digits "120020212212002"),(digits "2021")⟩,
  ⟨7,8,(digits "212102120202121"),(digits "002")⟩,
  ⟨1,3,(digits "002120020212212"),(digits "020")⟩,
  ⟨7,5,(digits "121212102120202"),(digits "0212")⟩,
  ⟨1,3,(digits "212002120020212"),(digits "202")⟩,
  ⟨7,6,(digits "202121212102120"),(digits "0200")⟩,
  ⟨5,5,(digits "212102120202121"),(digits "0121")⟩,
  ⟨5,3,(digits "120202121212102"),(digits "1200")⟩,
  ⟨5,6,(digits "121212102120202"),(digits "202")⟩,
  ⟨5,4,(digits "102120202121212"),(digits "0200")⟩]

theorem strip6_ok : Forward.inspect (digits "102120202121212") (digits "0200")
    strip6 (bits 1 >>> 968) 657 pulse (digits "1212")=true := by
  decide +kernel

def strip7 : Forward.Track := [
  ⟨1,2,(digits "120020212212002"),(digits "2020")⟩,
  ⟨25,19,(digits "021202021212121"),(digits "012")⟩,
  ⟨1,2,(digits "200202122120021"),(digits "202")⟩,
  ⟨7,5,(digits "121021202021212"),(digits "0202")⟩,
  ⟨1,2,(digits "021200202122120"),(digits "2021")⟩,
  ⟨25,19,(digits "210212020212121"),(digits "01")⟩,
  ⟨1,2,(digits "212002021221200"),(digits "202")⟩,
  ⟨7,5,(digits "121210212020212"),(digits "0202")⟩,
  ⟨1,2,(digits "200212002021221"),(digits "2021")⟩,
  ⟨25,19,(digits "212102120202121"),(digits "01")⟩,
  ⟨1,2,(digits "002120020212212"),(digits "202")⟩,
  ⟨7,5,(digits "121212102120202"),(digits "0202")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "2021")⟩,
  ⟨25,19,(digits "212121021202021"),(digits "01")⟩,
  ⟨1,2,(digits "120021200202122"),(digits "202")⟩,
  ⟨25,17,(digits "121210212020212"),(digits "121")⟩]

theorem strip7_ok : Forward.inspect (digits "121210212020212") (digits "121")
    strip7 (bits 1 >>> 1086) 740 (digits "102120202121212") (digits "0200")=true := by
  decide +kernel

def strip8 : Forward.Track := [
  ⟨1,3,(digits "200212002021221"),(digits "212")⟩,
  ⟨7,6,(digits "212121210212020"),(digits "0121")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "2020")⟩,
  ⟨25,17,(digits "121212102120202"),(digits "1212")⟩,
  ⟨1,3,(digits "212002120020212"),(digits "212")⟩,
  ⟨7,6,(digits "202121212102120"),(digits "0121")⟩,
  ⟨1,2,(digits "212212002120020"),(digits "2020")⟩,
  ⟨25,17,(digits "021212121021202"),(digits "1212")⟩,
  ⟨5,6,(digits "121021202021212"),(digits "22")⟩,
  ⟨1,1,(digits "021200202122120"),(digits "02")⟩,
  ⟨7,6,(digits "212121021202021"),(digits "1212")⟩,
  ⟨1,1,(digits "120021200202122"),(digits "1221")⟩,
  ⟨25,20,(digits "121210212020212"),(digits "122")⟩,
  ⟨5,6,(digits "212020212121210"),(digits "2")⟩,
  ⟨1,1,(digits "002021221200212"),(digits "02")⟩,
  ⟨7,6,(digits "210212020212121"),(digits "1212")⟩]

theorem strip8_ok : Forward.inspect (digits "210212020212121") (digits "1212")
    strip8 (bits 1 >>> 1272) 864 (digits "121210212020212") (digits "121")=true := by
  decide +kernel

def strip9 : Forward.Track := [
  ⟨5,5,pulse,(digits "1212")⟩,
  ⟨1,3,(digits "021221200212002"),(digits "02")⟩,
  ⟨25,19,(digits "202121212102120"),(digits "2")⟩,
  ⟨1,1,(digits "212212002120020"),(digits "02")⟩,
  ⟨7,6,(digits "120202121212102"),(digits "1212")⟩,
  ⟨1,1,(digits "020212212002120"),(digits "1221")⟩,
  ⟨25,20,(digits "202021212121021"),(digits "122")⟩,
  ⟨1,3,(digits "202122120021200"),(digits "20")⟩,
  ⟨7,6,(digits "021202021212121"),[cold]⟩,
  ⟨1,2,(digits "200202122120021"),(digits "2")⟩,
  ⟨25,17,(digits "212020212121210"),(digits "1")⟩,
  ⟨5,6,(digits "212121210212020"),(digits "2")⟩,
  ⟨1,1,(digits "221200212002021"),(digits "02")⟩,
  ⟨7,6,pulse,(digits "1212")⟩,
  ⟨5,5,(digits "121210212020212"),(digits "1212")⟩,
  ⟨1,3,(digits "200212002021221"),(digits "02")⟩]

theorem strip9_ok : Forward.inspect (digits "200212002021221") (digits "02")
    strip9 (bits 1 >>> 1424) 967 (digits "210212020212121") (digits "1212")=true := by
  decide +kernel

def strip10 : Forward.Track := [
  ⟨25,19,(digits "212102120202121"),(digits "2")⟩,
  ⟨1,1,(digits "002120020212212"),(digits "02")⟩,
  ⟨7,6,(digits "121212102120202"),(digits "1212")⟩,
  ⟨5,5,(digits "102120202121212"),(digits "1212")⟩,
  ⟨1,3,(digits "120020212212002"),(digits "02")⟩,
  ⟨7,7,(digits "212102120202121"),(digits "020")⟩,
  ⟨1,2,(digits "002120020212212"),(digits "202")⟩,
  ⟨25,19,(digits "121021202021212"),(digits "01")⟩,
  ⟨1,2,(digits "021200202122120"),(digits "202")⟩,
  ⟨7,5,(digits "212121021202021"),(digits "0202")⟩,
  ⟨1,2,(digits "120021200202122"),(digits "2021")⟩,
  ⟨7,8,(digits "021212121021202"),(digits "002")⟩,
  ⟨1,3,(digits "122120021200202"),(digits "020")⟩,
  ⟨7,5,(digits "202021212121021"),(digits "0212")⟩,
  ⟨1,3,(digits "202122120021200"),(digits "202")⟩,
  ⟨7,6,(digits "021202021212121"),(digits "0200")⟩]

theorem strip10_ok : Forward.inspect (digits "021202021212121") (digits "0200")
    strip10 (bits 1 >>> 1574) 1071 (digits "200212002021221") (digits "02")=true := by
  decide +kernel

def strip11 : Forward.Track := [
  ⟨5,5,(digits "021212121021202"),(digits "0121")⟩,
  ⟨5,3,(digits "121021202021212"),(digits "1200")⟩,
  ⟨5,6,(digits "202021212121021"),(digits "202")⟩,
  ⟨5,4,(digits "212121021202021"),(digits "0200")⟩,
  ⟨1,2,(digits "120021200202122"),(digits "2020")⟩,
  ⟨25,19,(digits "121210212020212"),(digits "012")⟩,
  ⟨1,2,(digits "200212002021221"),(digits "202")⟩,
  ⟨7,5,(digits "212121210212020"),(digits "0202")⟩,
  ⟨1,2,(digits "221200212002021"),(digits "2021")⟩,
  ⟨25,19,(digits "121212102120202"),(digits "01")⟩,
  ⟨1,2,(digits "212002120020212"),(digits "202")⟩,
  ⟨7,5,(digits "202121212102120"),(digits "0202")⟩,
  ⟨1,2,(digits "212212002120020"),(digits "2021")⟩,
  ⟨25,19,(digits "021212121021202"),(digits "01")⟩,
  ⟨1,2,(digits "122120021200202"),(digits "202")⟩,
  ⟨7,5,(digits "202021212121021"),(digits "0202")⟩]

theorem strip11_ok : Forward.inspect (digits "202021212121021") (digits "0202")
    strip11 (bits 1 >>> 1710) 1167 (digits "021202021212121") (digits "0200")=true := by
  decide +kernel

def strip12 : Forward.Track := [
  ⟨1,2,(digits "202122120021200"),(digits "2021")⟩,
  ⟨25,19,pulse,(digits "01")⟩,
  ⟨1,2,(digits "021221200212002"),(digits "202")⟩,
  ⟨25,17,(digits "202121212102120"),(digits "121")⟩,
  ⟨1,3,(digits "212212002120020"),(digits "212")⟩,
  ⟨7,6,(digits "120202121212102"),(digits "0121")⟩,
  ⟨1,2,(digits "020212212002120"),(digits "2020")⟩,
  ⟨25,17,(digits "202021212121021"),(digits "1212")⟩,
  ⟨1,3,(digits "202122120021200"),(digits "212")⟩,
  ⟨7,6,(digits "021202021212121"),(digits "0121")⟩,
  ⟨1,2,(digits "200202122120021"),(digits "2020")⟩,
  ⟨25,17,(digits "212020212121210"),(digits "1212")⟩,
  ⟨5,6,(digits "212121210212020"),(digits "22")⟩,
  ⟨1,1,(digits "221200212002021"),(digits "02")⟩,
  ⟨7,6,pulse,(digits "1212")⟩,
  ⟨1,1,(digits "021221200212002"),(digits "1221")⟩]

theorem strip12_ok : Forward.inspect (digits "021221200212002") (digits "1221")
    strip12 (bits 1 >>> 1864) 1269 (digits "202021212121021") (digits "0202")=true := by
  decide +kernel

def strip13 : Forward.Track := [
  ⟨25,20,(digits "202121212102120"),(digits "122")⟩,
  ⟨5,6,(digits "212102120202121"),(digits "2")⟩,
  ⟨1,1,(digits "002120020212212"),(digits "02")⟩,
  ⟨7,6,(digits "121212102120202"),(digits "1212")⟩,
  ⟨5,5,(digits "102120202121212"),(digits "1212")⟩,
  ⟨1,3,(digits "120020212212002"),(digits "02")⟩,
  ⟨25,19,(digits "021202021212121"),(digits "2")⟩,
  ⟨1,1,(digits "200202122120021"),(digits "02")⟩,
  ⟨7,6,(digits "121021202021212"),(digits "1212")⟩,
  ⟨1,1,(digits "021200202122120"),(digits "1221")⟩,
  ⟨25,20,(digits "210212020212121"),(digits "122")⟩,
  ⟨1,3,(digits "212002021221200"),(digits "20")⟩,
  ⟨7,6,(digits "121210212020212"),[cold]⟩,
  ⟨1,2,(digits "200212002021221"),(digits "2")⟩,
  ⟨25,17,(digits "212102120202121"),(digits "1")⟩,
  ⟨1,3,(digits "002120020212212"),(digits "2")⟩]

theorem strip13_ok : Forward.inspect (digits "002120020212212") (digits "2")
    strip13 (bits 1 >>> 2030) 1379 (digits "021221200212002") (digits "1221")=true := by
  decide +kernel

def strip14 : Forward.Track := [
  ⟨7,6,(digits "121212102120202"),[cold]⟩,
  ⟨1,2,(digits "212002120020212"),(digits "2")⟩,
  ⟨25,17,(digits "212121021202021"),(digits "1")⟩,
  ⟨1,3,(digits "120021200202122"),(digits "2")⟩,
  ⟨7,6,(digits "021212121021202"),[cold]⟩,
  ⟨1,2,(digits "122120021200202"),(digits "2")⟩,
  ⟨25,17,(digits "212121210212020"),(digits "1")⟩,
  ⟨5,6,(digits "210212020212121"),(digits "2")⟩,
  ⟨1,1,(digits "212002021221200"),(digits "02")⟩,
  ⟨7,6,(digits "121210212020212"),(digits "1212")⟩,
  ⟨5,5,(digits "212020212121210"),(digits "1212")⟩,
  ⟨1,3,(digits "002021221200212"),(digits "02")⟩,
  ⟨25,19,(digits "120202121212102"),(digits "2")⟩,
  ⟨1,1,(digits "020212212002120"),(digits "02")⟩,
  ⟨7,6,(digits "102120202121212"),(digits "1212")⟩,
  ⟨1,1,(digits "120020212212002"),(digits "1221")⟩]

theorem strip14_ok : Forward.inspect (digits "120020212212002") (digits "1221")
    strip14 (bits 1 >>> 2200) 1498 (digits "002120020212212") (digits "2")=true := by
  decide +kernel

def strip15 : Forward.Track := [
  ⟨7,8,(digits "212102120202121"),(digits "020")⟩,
  ⟨1,2,(digits "002120020212212"),(digits "202")⟩,
  ⟨25,19,(digits "121021202021212"),(digits "01")⟩,
  ⟨1,2,(digits "021200202122120"),(digits "202")⟩,
  ⟨7,5,(digits "212121021202021"),(digits "0202")⟩,
  ⟨1,2,(digits "120021200202122"),(digits "2021")⟩,
  ⟨7,8,(digits "021212121021202"),(digits "002")⟩,
  ⟨1,3,(digits "122120021200202"),(digits "020")⟩,
  ⟨7,5,(digits "202021212121021"),(digits "0212")⟩,
  ⟨1,3,(digits "202122120021200"),(digits "202")⟩,
  ⟨7,6,(digits "021202021212121"),(digits "0200")⟩,
  ⟨1,2,(digits "200202122120021"),(digits "1212")⟩,
  ⟨7,6,(digits "121021202021212"),(digits "1212")⟩,
  ⟨1,3,(digits "021200202122120"),(digits "02")⟩,
  ⟨7,7,(digits "212121021202021"),(digits "020")⟩,
  ⟨1,2,(digits "120021200202122"),(digits "202")⟩]

theorem strip15_ok : Forward.inspect (digits "120021200202122") (digits "202")
    strip15 (bits 1 >>> 2352) 1599 (digits "120020212212002") (digits "1221")=true := by
  decide +kernel

def strip16 : Forward.Track := [
  ⟨25,19,(digits "121210212020212"),(digits "01")⟩,
  ⟨1,2,(digits "200212002021221"),(digits "202")⟩,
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

theorem strip16_ok : Forward.inspect pulse [cold]
    strip16 (bits 1 >>> 2466) 1682 (digits "120021200202122") (digits "202")=true := by
  decide +kernel

def route : Forward.Track := (strip0++(strip1++(strip2++(strip3++(strip4++(strip5++(strip6++(strip7++(strip8++(strip9++(strip10++(strip11++(strip12++(strip13++(strip14++(strip15++strip16))))))))))))))))

theorem checked : Forward.inspect pulse [cold] route (bits 1) 0 pulse [cold]=true :=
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
    strip16_ok))))))))))))))))

theorem active {x : Tape} {n i : Nat} (hn : 2≤n) (u : At x n pulse) (h : Ahead x n i)
    (p : Window x n 2619 (word 1)) :
    Ahead x (n+2619) (i+119) :=
  run_path hn checked rfl rfl u h p

end Front1

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin
