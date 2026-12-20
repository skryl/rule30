import Rule30.BobbinRelayRailTwinStageRaceOpposedDrain

/-! The rear gains two pulses before any change of reference tick. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Drain
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 14000

def pathFull : Route := [
  ⟨3,digits "021221200212002",0,digits "210202000"⟩,
  ⟨9,digits "212020212121210",0,digits "0212121212"⟩,
  ⟨3,digits "002021221200212",0,digits "1221200212"⟩,
  ⟨27,digits "120202121212102",0,digits "12222102210202"⟩,
  ⟨3,digits "020212212002120",0,digits "02210202000202"⟩,
  ⟨9,digits "102120202121212",0,digits "10021212121212"⟩,
  ⟨3,digits "120020212212002",0,digits "12122120021221"⟩,
  ⟨27,digits "021202021212121",0,digits "021222210221020200"⟩,
  ⟨3,digits "200202122120021",0,digits "200221020200020212"⟩,
  ⟨27,digits "212020212121210",0,digits "21202022121212121212121"⟩,
  ⟨7,digits "212121210212020",0,digits "21212121212002121210221"⟩,
  ⟨3,digits "221200212002021",0,digits "22120021221210221020200"⟩,
  ⟨9,digits "020212121210212",0,digits "0202121212121212221021221"⟩,
  ⟨3,digits "021221200212002",0,digits "02122120021221202000212121"⟩,
  ⟨9,digits "212020212121210",0,digits "2120202121212121222120021221"⟩,
  ⟨3,digits "002021221200212",0,digits "0020212212002122102121212122"⟩,
  ⟨27,digits "120202121212102",0,digits "120202121212102120202221200212"⟩,
  ⟨7,digits "121212102120202",0,digits "121212102120202121212102122221"⟩,
  ⟨7,digits "102120202121212",0,digits "1021202021212121021202021200212"⟩,
  ⟨7,digits "202121212102120",0,digits "2021212121021202021212121002212"⟩,
  ⟨3,digits "212212002120020",0,digits "21221200212002021221200212121212"⟩,
  ⟨27,digits "021212121021202",0,digits "0212121210212020212121210212222120"⟩,
  ⟨3,digits "122120021200202",0,digits "1221200212002021221200212002210222"⟩,
  ⟨9,digits "202021212121021",0,digits "20202121212102120202121212100212222"⟩,
  ⟨3,digits "202122120021200",0,digits "202122120021200202122120021212210221"⟩,
  ⟨27,digits "020212121210212",2,digits "222102210"⟩]

theorem checkFull : accepts pulse (endMark) pathFull (bits >>> 0) pulse endMark=true :=
  by decide +kernel

theorem throughFull {x : Tape} {n j : Nat} (h : At x n (train pulse endMark j))
    (w : Window x n 268 (bits).testBit) :
    At x (n+268) (train pulse (endMark) (j+2)) := verified checkFull h w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Drain
