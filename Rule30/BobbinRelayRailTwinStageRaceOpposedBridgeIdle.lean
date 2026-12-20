import Rule30.BobbinRelayRailTwinStageRaceOpposedBridge

/-! The complete trailer and the released pulse count are checked at each cut. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Bridge
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 16000

def IdlePart0 : Route := [
  ⟨3,digits "021221200212002",0,digits "021221200212"⟩,
  ⟨9,digits "212020212121210",0,digits "21202021212121"⟩,
  ⟨3,digits "002021221200212",0,digits "002021221200212"⟩,
  ⟨27,digits "120202121212102",0,digits "12020212121210212"⟩,
  ⟨3,digits "020212212002120",0,digits "02021221200212002"⟩,
  ⟨9,digits "102120202121212",0,digits "10212020212121210"⟩,
  ⟨3,digits "120020212212002",0,digits "12002021221200212"⟩,
  ⟨27,digits "021202021212121",1,digits "0212"⟩,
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
  ⟨27,digits "021212121021202",1,digits "021212"⟩]

theorem IdlePart0_ok : accepts (digits "021212121021202") (digits "021212")
    IdlePart0 Drain.bits pulse idle=true := by decide +kernel

def IdlePart1 : Route := [
  ⟨3,digits "122120021200202",0,digits "122120"⟩,
  ⟨9,digits "202021212121021",0,digits "2020212"⟩,
  ⟨3,digits "202122120021200",0,digits "2021221"⟩,
  ⟨27,digits "020212121210212",0,digits "02021212121"⟩]

theorem IdlePart1_ok : accepts pulse idle
    IdlePart1 (Drain.bits >>> 226) (digits "021212121021202") (digits "021212")=true := by decide +kernel

def pathIdle : Route := (IdlePart0++IdlePart1)

theorem checkedIdle : accepts pulse idle pathIdle Drain.bits pulse idle=true :=
  (compose IdlePart0_ok
    IdlePart1_ok)

theorem passIdle {x : Tape} {n j : Nat} (h : At x n (train pulse idle j))
    (w : Window x n 268 Drain.bits.testBit) :
    At x (n+268) (train pulse idle (j+2)) := verified checkedIdle h w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Bridge
