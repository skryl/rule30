import Rule30.BobbinRelayRailTwinStageRaceOpposedBridge

/-! The complete trailer and the released pulse count are checked at each cut. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Bridge
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 16000

def ClearedPart0 : Route := [
  ⟨3,digits "021221200212002",0,digits "0212122121022"⟩,
  ⟨9,digits "212020212121210",0,digits "21202022102121"⟩,
  ⟨3,digits "002021221200212",0,digits "00202121210221"⟩,
  ⟨27,digits "120202121212102",0,digits "120202121212121221"⟩,
  ⟨3,digits "020212212002120",0,digits "020212212002122102"⟩,
  ⟨9,digits "102120202121212",1,digits "10212"⟩,
  ⟨3,digits "120020212212002",0,digits "12002"⟩,
  ⟨27,digits "021202021212121",0,digits "02120202"⟩,
  ⟨7,digits "021212121021202",0,digits "021212121"⟩]

theorem ClearedPart0_ok : accepts (digits "021212121021202") (digits "021212121")
    ClearedPart0 bits pulse (Keep.marker true)=true := by decide +kernel

def ClearedPart1 : Route := [
  ⟨7,digits "121021202021212",0,digits "12102120202"⟩,
  ⟨7,digits "202021212121021",0,digits "202021212121"⟩,
  ⟨3,digits "202122120021200",0,digits "2021221200212"⟩,
  ⟨9,digits "021202021212121",0,digits "021202021212121"⟩,
  ⟨3,digits "200202122120021",0,digits "2002021221200212"⟩,
  ⟨27,digits "212020212121210",0,digits "212020212121210212"⟩,
  ⟨3,digits "002021221200212",0,digits "002021221200212002"⟩,
  ⟨9,digits "210212020212121",0,digits "210212020212121210"⟩,
  ⟨3,digits "212002021221200",0,digits "212002021221200212"⟩,
  ⟨27,digits "102120202121212",1,digits "10212"⟩,
  ⟨7,digits "202121212102120",0,digits "20212"⟩,
  ⟨7,digits "212102120202121",0,digits "21210"⟩,
  ⟨7,digits "120202121212102",0,digits "120202"⟩,
  ⟨3,digits "020212212002120",0,digits "020212"⟩,
  ⟨27,digits "202021212121021",0,digits "202021212"⟩,
  ⟨3,digits "202122120021200",0,digits "202122120"⟩,
  ⟨9,digits "021202021212121",0,digits "0212020212"⟩,
  ⟨3,digits "200202122120021",0,digits "2002021221"⟩,
  ⟨27,digits "212020212121210",0,digits "21202021212121"⟩]

theorem ClearedPart1_ok : accepts (digits "212020212121210") (digits "21202021212121")
    ClearedPart1 (bits >>> 91) (digits "021212121021202") (digits "021212121")=true := by decide +kernel

def ClearedPart2 : Route := [
  ⟨3,digits "002021221200212",0,digits "002021221200212"⟩,
  ⟨9,digits "210212020212121",0,digits "21021202021212121"⟩,
  ⟨3,digits "212002021221200",0,digits "212002021221200212"⟩,
  ⟨27,digits "102120202121212",1,digits "10212"⟩,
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
  ⟨27,digits "021212121021202",0,digits "02121212102"⟩,
  ⟨3,digits "122120021200202",0,digits "12212002120"⟩,
  ⟨9,digits "202021212121021",0,digits "20202121212"⟩,
  ⟨3,digits "202122120021200",0,digits "20212212002"⟩,
  ⟨27,digits "020212121210212",0,digits "02021212121"⟩]

theorem ClearedPart2_ok : accepts pulse idle
    ClearedPart2 (bits >>> 282) (digits "212020212121210") (digits "21202021212121")=true := by decide +kernel

def pathCleared : Route := (ClearedPart0++(ClearedPart1++ClearedPart2))

theorem checkedCleared : accepts pulse idle pathCleared bits pulse (Keep.marker true)=true :=
  (compose ClearedPart0_ok
    (compose ClearedPart1_ok
    ClearedPart2_ok))

theorem passCleared {x : Tape} {n j : Nat} (h : At x n (train pulse (Keep.marker true) j))
    (w : Window x n 534 bits.testBit) :
    At x (n+534) (train pulse idle (j+3)) := verified checkedCleared h w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Bridge
