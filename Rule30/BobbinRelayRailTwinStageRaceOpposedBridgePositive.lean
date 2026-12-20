import Rule30.BobbinRelayRailTwinStageRaceOpposedBridge

/-! The complete trailer and the released pulse count are checked at each cut. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Bridge
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 16000

def PositivePart0 : Route := [
  ⟨3,digits "021221200212002",0,digits "2102221212"⟩,
  ⟨9,digits "212020212121210",0,digits "02122221212"⟩,
  ⟨3,digits "002021221200212",0,digits "12210221022"⟩,
  ⟨27,digits "120202121212102",0,digits "12222102210221"⟩,
  ⟨3,digits "020212212002120",0,digits "02210202000221"⟩,
  ⟨9,digits "102120202121212",0,digits "100212121212002"⟩,
  ⟨3,digits "120020212212002",0,digits "1212212002121212"⟩,
  ⟨27,digits "021202021212121",0,digits "021222210221020222120"⟩]

theorem PositivePart0_ok : accepts (digits "021202021212121") (digits "021222210221020222120")
    PositivePart0 bits pulse (Keep.marker false)=true := by decide +kernel

def PositivePart1 : Route := [
  ⟨7,digits "021212121021202",0,digits "021200212212020020200"⟩,
  ⟨7,digits "121021202021212",0,digits "121002212020221200212"⟩,
  ⟨7,digits "202021212121021",0,digits "2020221020212100202020"⟩,
  ⟨3,digits "202122120021200",0,digits "2021212100212222121202"⟩,
  ⟨9,digits "021202021212121",0,digits "02120202212121210221212"⟩,
  ⟨3,digits "200202122120021",0,digits "20020212121212121021221"⟩,
  ⟨27,digits "212020212121210",1,digits "22102210221"⟩,
  ⟨3,digits "002021221200212",0,digits "020221212121"⟩,
  ⟨9,digits "210212020212121",0,digits "21212121210221"⟩,
  ⟨3,digits "212002021221200",0,digits "212212002120202"⟩,
  ⟨27,digits "102120202121212",0,digits "1021202022212002121"⟩]

theorem PositivePart1_ok : accepts (digits "102120202121212") (digits "1021202022212002121")
    PositivePart1 (bits >>> 84) (digits "021202021212121") (digits "021222210221020222120")=true := by decide +kernel

def PositivePart2 : Route := [
  ⟨7,digits "202121212102120",0,digits "202121212102122221212"⟩,
  ⟨7,digits "212102120202121",0,digits "212102120202120021212"⟩,
  ⟨7,digits "120202121212102",0,digits "1202021212121002212002"⟩,
  ⟨3,digits "020212212002120",0,digits "0202122120021212121212"⟩,
  ⟨27,digits "202021212121021",1,digits "2222120202"⟩,
  ⟨3,digits "202122120021200",0,digits "22102221212"⟩,
  ⟨9,digits "021202021212121",0,digits "002122221212"⟩,
  ⟨3,digits "200202122120021",0,digits "212210221022"⟩,
  ⟨27,digits "212020212121210",0,digits "212222102210221"⟩,
  ⟨3,digits "002021221200212",0,digits "002210202000221"⟩,
  ⟨9,digits "210212020212121",0,digits "2100212121212002"⟩,
  ⟨3,digits "212002021221200",0,digits "21212212002121212"⟩,
  ⟨27,digits "102120202121212",0,digits "1021222210221020222120"⟩]

theorem PositivePart2_ok : accepts (digits "102120202121212") (digits "1021222210221020222120")
    PositivePart2 (bits >>> 189) (digits "102120202121212") (digits "1021202022212002121")=true := by decide +kernel

def PositivePart3 : Route := [
  ⟨3,digits "120020212212002",0,digits "12002210202000202020212"⟩,
  ⟨9,digits "212102120202121",0,digits "21210021212121212100202"⟩,
  ⟨3,digits "002120020212212",0,digits "00212122120021221212022"⟩,
  ⟨27,digits "121021202021212",0,digits "121021222210221020200021"⟩,
  ⟨3,digits "021200202122120",0,digits "021200221020200020212122"⟩,
  ⟨9,digits "212121021202021",0,digits "212121002121212121221200"⟩,
  ⟨3,digits "120021200202122",0,digits "120021212212002122102222"⟩,
  ⟨27,digits "121210212020212",0,digits "121210212222102210202002"⟩,
  ⟨3,digits "200212002021221",0,digits "200212002210202000202120"⟩,
  ⟨9,digits "212121210212020",0,digits "212121210021212121212210"⟩,
  ⟨3,digits "221200212002021",0,digits "221200212122120021221020"⟩,
  ⟨27,digits "121212102120202",0,digits "121212102122221022102020"⟩,
  ⟨3,digits "212002120020212",0,digits "212002120022102020002021"⟩,
  ⟨9,digits "202121212102120",0,digits "202121212100212121212122"⟩,
  ⟨3,digits "212212002120020",0,digits "212212002121221200212210"⟩,
  ⟨27,digits "021212121021202",0,digits "021212121021222210221020"⟩,
  ⟨3,digits "122120021200202",0,digits "122120021200221020200020"⟩,
  ⟨9,digits "202021212121021",0,digits "202021212121002121212121"⟩,
  ⟨3,digits "202122120021200",0,digits "202122120021212212002122"⟩,
  ⟨27,digits "020212121210212",1,digits "222102210"⟩]

theorem PositivePart3_ok : accepts pulse Drain.endMark
    PositivePart3 (bits >>> 324) (digits "102120202121212") (digits "1021222210221020222120")=true := by decide +kernel

def pathPositive : Route := (PositivePart0++(PositivePart1++(PositivePart2++PositivePart3)))

theorem checkedPositive : accepts pulse Drain.endMark pathPositive bits pulse (Keep.marker false)=true :=
  (compose PositivePart0_ok
    (compose PositivePart1_ok
    (compose PositivePart2_ok
    PositivePart3_ok)))

theorem passPositive {x : Tape} {n j : Nat} (h : At x n (train pulse (Keep.marker false) j))
    (w : Window x n 534 bits.testBit) :
    At x (n+534) (train pulse Drain.endMark (j+3)) := verified checkedPositive h w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Bridge
