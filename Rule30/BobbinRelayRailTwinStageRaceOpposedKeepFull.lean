import Rule30.BobbinRelayRailTwinStageRaceOpposedKeep

/-! The rear gains two pulses before eight more are added by the elapsed time. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Keep
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 14000

def pathFull : Route := [
  ⟨7,digits "121210212020212",0,digits "0021221202000221212221"⟩,
  ⟨7,digits "212020212121210",0,digits "0221202022121212212002"⟩,
  ⟨7,digits "212121210212020",0,digits "22102021210020212212020"⟩,
  ⟨3,digits "221200212002021",0,digits "21210021222212121221212"⟩,
  ⟨27,digits "121212102120202",0,digits "12121212121212122121222102"⟩,
  ⟨7,digits "102120202121212",0,digits "10212020221212121212022100"⟩,
  ⟨7,digits "202121212102120",0,digits "202121212121200212121212121"⟩,
  ⟨7,digits "212102120202121",0,digits "21210212020222102122121212121"⟩,
  ⟨3,digits "002120020212212",0,digits "002120020212122212020202020202"⟩,
  ⟨27,digits "121021202021212",0,digits "12102120202121212121210020212100"⟩,
  ⟨7,digits "202021212121021",0,digits "20202121212102120202212121022102"⟩,
  ⟨7,digits "212121021202021",0,digits "21212102120202121212121200202212"⟩,
  ⟨7,digits "021202021212121",0,digits "021202021212121021202022210222102"⟩,
  ⟨7,digits "021212121021202",0,digits "021212121021202021212121021212122"⟩,
  ⟨7,digits "121021202021212",0,digits "1210212020212121210212020212002210"⟩,
  ⟨7,digits "202021212121021",0,digits "20202121212102120202121212100221212"⟩,
  ⟨3,digits "202122120021200",0,digits "202122120021200202122120021212121212"⟩,
  ⟨27,digits "020212121210212",2,digits "222120202"⟩]

theorem checkFull : accepts pulse (marker false) pathFull (gate false >>> 0) pulse Turn.endMark=true :=
  by decide +kernel

theorem throughFull {x : Tape} {n j : Nat} (h : At x n (train pulse Turn.endMark j))
    (w : Window x n 174 (gate false).testBit) :
    At x (n+174) (train pulse (marker false) (j+2)) := verified checkFull h w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Keep
