import Rule30.BobbinRelayRailTwinStageRaceOpposedTwice

/-! The complete trailer and the released pulse count are checked at each cut. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Twice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 16000

def QuietPart0 : Route := [
  ⟨3,digits "021221200212002",0,digits "0212122121022"⟩,
  ⟨9,digits "212020212121210",0,digits "21202022102121"⟩,
  ⟨3,digits "002021221200212",0,digits "00202121210221"⟩,
  ⟨27,digits "120202121212102",0,digits "120202121212121221"⟩,
  ⟨3,digits "020212212002120",0,digits "020212212002122102"⟩,
  ⟨9,digits "102120202121212",1,digits "10212"⟩,
  ⟨3,digits "120020212212002",0,digits "12002"⟩,
  ⟨27,digits "021202021212121",0,digits "02120202"⟩,
  ⟨3,digits "200202122120021",0,digits "20020212"⟩,
  ⟨9,digits "121021202021212",0,digits "1210212020"⟩]

theorem QuietPart0_ok : accepts (digits "121021202021212") (digits "1210212020")
    QuietPart0 bits pulse (Keep.marker true)=true := by decide +kernel

def QuietPart1 : Route := [
  ⟨3,digits "021200202122120",0,digits "02120020212"⟩,
  ⟨27,digits "210212020212121",0,digits "21021202021212"⟩,
  ⟨3,digits "212002021221200",0,digits "21200202122120"⟩,
  ⟨9,digits "121210212020212",0,digits "121210212020212"⟩,
  ⟨3,digits "200212002021221",0,digits "200212002021221"⟩,
  ⟨27,digits "212102120202121",1,digits "2121"⟩]

theorem QuietPart1_ok : accepts (digits "212102120202121") (digits "2121")
    QuietPart1 (bits >>> 96) (digits "121021202021212") (digits "1210212020")=true := by decide +kernel

def QuietPart2 : Route := [
  ⟨3,digits "002120020212212",0,digits "00212"⟩,
  ⟨9,digits "121212102120202",0,digits "1212121"⟩,
  ⟨3,digits "212002120020212",0,digits "21200212"⟩,
  ⟨27,digits "212121021202021",0,digits "2121210212"⟩,
  ⟨3,digits "120021200202122",0,digits "1200212002"⟩,
  ⟨9,digits "021212121021202",0,digits "0212121210"⟩,
  ⟨3,digits "122120021200202",0,digits "1221200212"⟩,
  ⟨27,digits "212121210212020",0,digits "212121210212"⟩,
  ⟨3,digits "221200212002021",0,digits "221200212002"⟩,
  ⟨9,digits "020212121210212",0,digits "020212121210"⟩,
  ⟨3,digits "021221200212002",0,digits "021221200212"⟩,
  ⟨27,digits "202121212102120",0,digits "20212121210212"⟩,
  ⟨3,digits "212212002120020",0,digits "21221200212002"⟩,
  ⟨9,digits "120202121212102",0,digits "12020212121210"⟩,
  ⟨3,digits "020212212002120",0,digits "02021221200212"⟩,
  ⟨27,digits "202021212121021",0,digits "2020212121210212"⟩,
  ⟨3,digits "202122120021200",0,digits "2021221200212002"⟩,
  ⟨9,digits "021202021212121",0,digits "0212020212121210"⟩,
  ⟨3,digits "200202122120021",0,digits "2002021221200212"⟩,
  ⟨27,digits "212020212121210",0,digits "212020212121210212"⟩,
  ⟨3,digits "002021221200212",0,digits "002021221200212002"⟩,
  ⟨9,digits "210212020212121",0,digits "210212020212121210"⟩,
  ⟨3,digits "212002021221200",0,digits "212002021221200212"⟩,
  ⟨27,digits "102120202121212",1,digits "10212"⟩]

theorem QuietPart2_ok : accepts (digits "102120202121212") (digits "10212")
    QuietPart2 (bits >>> 168) (digits "212102120202121") (digits "2121")=true := by decide +kernel

def QuietPart3 : Route := [
  ⟨3,digits "120020212212002",0,digits "12002"⟩,
  ⟨9,digits "212102120202121",0,digits "21210"⟩,
  ⟨3,digits "002120020212212",0,digits "00212"⟩,
  ⟨27,digits "121021202021212",0,digits "1210212"⟩,
  ⟨3,digits "021200202122120",0,digits "0212002"⟩,
  ⟨9,digits "212121021202021",0,digits "2121210"⟩,
  ⟨3,digits "120021200202122",0,digits "1200212"⟩,
  ⟨27,digits "121210212020212",0,digits "121210212"⟩,
  ⟨3,digits "200212002021221",0,digits "200212002"⟩,
  ⟨9,digits "212121210212020",0,digits "212121210"⟩,
  ⟨3,digits "221200212002021",0,digits "221200212"⟩,
  ⟨27,digits "121212102120202",0,digits "12121210212"⟩,
  ⟨3,digits "212002120020212",0,digits "21200212002"⟩,
  ⟨9,digits "202121212102120",0,digits "20212121210"⟩,
  ⟨3,digits "212212002120020",0,digits "21221200212"⟩,
  ⟨27,digits "021212121021202",0,digits "0212121210212"⟩,
  ⟨3,digits "122120021200202",0,digits "1221200212002"⟩,
  ⟨9,digits "202021212121021",0,digits "2020212121210"⟩,
  ⟨3,digits "202122120021200",0,digits "2021221200212"⟩,
  ⟨27,digits "020212121210212",0,digits "020212121210212"⟩,
  ⟨3,digits "021221200212002",0,digits "021221200212002"⟩,
  ⟨9,digits "212020212121210",0,digits "212020212121210"⟩,
  ⟨3,digits "002021221200212",0,digits "002021221200212"⟩,
  ⟨27,digits "120202121212102",0,digits "12020212121210212"⟩,
  ⟨3,digits "020212212002120",0,digits "02021221200212002"⟩,
  ⟨9,digits "102120202121212",0,digits "10212020212121210"⟩,
  ⟨3,digits "120020212212002",0,digits "12002021221200212"⟩,
  ⟨27,digits "021202021212121",1,digits "0212"⟩]

theorem QuietPart3_ok : accepts (digits "021202021212121") (digits "0212")
    QuietPart3 (bits >>> 420) (digits "102120202121212") (digits "10212")=true := by decide +kernel

def QuietPart4 : Route := [
  ⟨3,digits "200202122120021",0,digits "2002"⟩,
  ⟨27,digits "212020212121210",0,digits "2120202"⟩,
  ⟨7,digits "212121210212020",0,digits "21212121"⟩,
  ⟨3,digits "221200212002021",0,digits "221200212"⟩,
  ⟨9,digits "020212121210212",0,digits "02021212121"⟩,
  ⟨3,digits "021221200212002",0,digits "021221200212"⟩,
  ⟨9,digits "212020212121210",0,digits "21202021212121"⟩,
  ⟨3,digits "002021221200212",0,digits "002021221200212"⟩,
  ⟨27,digits "120202121212102",0,digits "12020212121210212"⟩,
  ⟨7,digits "121212102120202",0,digits "12121210212020212"⟩,
  ⟨7,digits "102120202121212",0,digits "10212020212121210"⟩,
  ⟨7,digits "202121212102120",0,digits "202121212102120202"⟩,
  ⟨3,digits "212212002120020",0,digits "212212002120020212"⟩,
  ⟨27,digits "021212121021202",1,digits "021212"⟩,
  ⟨3,digits "122120021200202",0,digits "122120"⟩,
  ⟨9,digits "202021212121021",0,digits "2020212"⟩,
  ⟨3,digits "202122120021200",0,digits "2021221"⟩,
  ⟨27,digits "020212121210212",0,digits "02021212121"⟩]

theorem QuietPart4_ok : accepts pulse Bridge.idle
    QuietPart4 (bits >>> 714) (digits "021202021212121") (digits "0212")=true := by decide +kernel

def pathQuiet : Route := (QuietPart0++(QuietPart1++(QuietPart2++(QuietPart3++QuietPart4))))

theorem checkedQuiet : accepts pulse Bridge.idle pathQuiet bits pulse (Keep.marker true)=true :=
  (compose QuietPart0_ok
    (compose QuietPart1_ok
    (compose QuietPart2_ok
    (compose QuietPart3_ok
    QuietPart4_ok))))

theorem passQuiet {x : Tape} {n j : Nat} (h : At x n (train pulse (Keep.marker true) j))
    (w : Window x n 898 bits.testBit) :
    At x (n+898) (train pulse Bridge.idle (j+5)) := verified checkedQuiet h w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Twice
