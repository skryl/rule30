import Rule30.BobbinRelayRailTwinStageTurnGatedDouble

/-!
The rear pulse count survives both alternatives through the same
cut that will expose the new front marker.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Double
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 390000000

private def finish0 : Route := [
  ⟨3,digits "212002021221200",0,digits "21200202000202120020212"⟩,
  ⟨9,digits "121210212020212",0,digits "121210212020002021221212"⟩,
  ⟨7,digits "212020212121210",1,digits "0212121212"⟩,
  ⟨3,digits "002021221200212",0,digits "1221200212"⟩,
  ⟨27,digits "120202121212102",0,digits "12222102210202"⟩,
  ⟨3,digits "020212212002120",0,digits "02210202000202"⟩,
  ⟨27,digits "202021212121021",0,digits "2020221212121212121"⟩,
  ⟨3,digits "202122120021200",0,digits "20212121212121212121"⟩,
  ⟨9,digits "021202021212121",0,digits "0212020221212121021202"⟩,
  ⟨7,digits "021212121021202",0,digits "02121212121200212212120"⟩,
  ⟨7,digits "121021202021212",0,digits "121021202022210212121212"⟩,
  ⟨7,digits "202021212121021",1,digits "2121212212"⟩,
  ⟨3,digits "202122120021200",0,digits "2122120202"⟩,
  ⟨27,digits "020212121210212",0,digits "02022212002121"⟩,
  ⟨7,digits "121210212020212",0,digits "1212102122221212"⟩,
  ⟨7,digits "212020212121210",0,digits "2120202120021212"⟩,
  ⟨7,digits "212121210212020",0,digits "21212121002212002"⟩,
  ⟨3,digits "221200212002021",0,digits "22120021212121212"⟩,
  ⟨27,digits "121212102120202",0,digits "12121210212222120202"⟩,
  ⟨3,digits "212002120020212",0,digits "212002120022102221212"⟩,
  ⟨9,digits "202121212102120",0,digits "2021212121002122221212"⟩,
  ⟨3,digits "212212002120020",0,digits "2122120021212210221022"⟩,
  ⟨27,digits "021212121021202",0,digits "0212121210212222102210221"⟩,
  ⟨3,digits "122120021200202",0,digits "1221200212002210202000221"⟩,
  ⟨9,digits "202021212121021",0,digits "20202121212100212121212002"⟩,
  ⟨3,digits "202122120021200",0,digits "202122120021212212002121212"⟩,
  ⟨27,digits "020212121210212",1,digits "22210221020222120"⟩]

private theorem check0 : accepts pulse (marker false) finish0 (suffix false)
    clock stopMark=true := by decide +kernel

private def finish1 : Route := [
  ⟨7,digits "020212121210212",0,digits "020212122120002212120202"⟩,
  ⟨3,digits "021221200212002",0,digits "021221202021212121212022"⟩,
  ⟨9,digits "212020212121210",0,digits "212020212022121221200202"⟩,
  ⟨3,digits "002021221200212",0,digits "002021221212212020212022"⟩,
  ⟨27,digits "120202121212102",0,digits "12020212121210022121221210221"⟩,
  ⟨3,digits "020212212002120",0,digits "020212212002121212121221212121"⟩,
  ⟨27,digits "202021212121021",1,digits "22221202022102210221"⟩,
  ⟨3,digits "202122120021200",0,digits "22102221212221020200"⟩,
  ⟨9,digits "021202021212121",0,digits "002122221212121021202"⟩,
  ⟨7,digits "021212121021202",0,digits "02212121221202221200212"⟩,
  ⟨7,digits "121021202021212",0,digits "121212002210221200212212"⟩,
  ⟨7,digits "202021212121021",0,digits "202022210202020221212122"⟩,
  ⟨3,digits "202122120021200",0,digits "2021212221212022120021212"⟩,
  ⟨27,digits "020212121210212",0,digits "02021212121212210222212020212"⟩,
  ⟨7,digits "121210212020212",0,digits "121210212020221021212121202221"⟩,
  ⟨7,digits "212020212121210",0,digits "2120202121212121002122221020200"⟩,
  ⟨7,digits "212121210212020",1,digits "2212121212102122"⟩,
  ⟨3,digits "221200212002021",0,digits "2121212121210221"⟩,
  ⟨27,digits "121212102120202",0,digits "1212121022102210"⟩,
  ⟨3,digits "212002120020212",0,digits "21200212020221212"⟩,
  ⟨9,digits "202121212102120",0,digits "202121212121212121"⟩,
  ⟨3,digits "212212002120020",0,digits "2122120021221200212"⟩,
  ⟨27,digits "021212121021202",1,digits "02221200"⟩,
  ⟨3,digits "122120021200202",0,digits "12122121"⟩,
  ⟨9,digits "202021212121021",0,digits "202022102"⟩,
  ⟨3,digits "202122120021200",0,digits "202121210"⟩,
  ⟨27,digits "020212121210212",0,digits "02021212121212"⟩]

private theorem check1 : accepts pulse (marker true) finish1 (suffix true)
    clock stopMark=true := by decide +kernel

theorem preserve {x : Tape} {n j : Nat} {c : Bool}
    (h : At x n (train clock stopMark (j+1))) (w : Window x n 277 (suffix c).testBit) :
    At x (n+277) (train pulse (marker c) (j+4)) := by
  cases c
  · exact verified check0 h w
  exact verified check1 h w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Double
