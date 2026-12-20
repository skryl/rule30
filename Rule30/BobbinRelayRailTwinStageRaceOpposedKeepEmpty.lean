import Rule30.BobbinRelayRailTwinStageRaceOpposedKeep

/-! The rear gains two pulses before eight more are added by the elapsed time. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Keep
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 14000

theorem beginZero :
    checkFor lastFive 7 (gate true) (digits "12212002122120000202020") 1 Turn.endMark=true :=
  by decide +kernel

def pathEmpty : Route := [
  ⟨7,digits "212020212121210",0,digits "2121212121210020212121212"⟩,
  ⟨7,digits "212121210212020",0,digits "2120022100022102212100212"⟩,
  ⟨3,digits "221200212002021",0,digits "2212102121202022120000212"⟩,
  ⟨27,digits "121212102120202",0,digits "121212100221202022121202210202"⟩,
  ⟨7,digits "102120202121212",0,digits "102120202210202121002020002121"⟩,
  ⟨7,digits "202121212102120",0,digits "202121212121021202022212121221"⟩,
  ⟨7,digits "212102120202121",0,digits "2121021202022102212122210202020"⟩,
  ⟨3,digits "002120020212212",0,digits "00212002021212102122102120222121"⟩,
  ⟨27,digits "121021202021212",0,digits "12102120202121212121210221212120202"⟩,
  ⟨7,digits "202021212121021",0,digits "20202121212102120202212022102210221"⟩,
  ⟨7,digits "212121021202021",0,digits "21212102120202121212121222221200212"⟩,
  ⟨7,digits "021202021212121",0,digits "021202021212121021202022121212121212"⟩,
  ⟨7,digits "021212121021202",0,digits "021212121021202021212121212002121210"⟩,
  ⟨7,digits "121021202021212",0,digits "1210212020212121210212020222102122120"⟩,
  ⟨7,digits "202021212121021",0,digits "2020212121210212020212121210212121202"⟩,
  ⟨3,digits "202122120021200",0,digits "20212212002120020212212002120021221212"⟩,
  ⟨27,digits "020212121210212",2,digits "0202221200212"⟩]

theorem checkEmpty : accepts pulse (marker true) pathEmpty (gate true >>> 7) (digits "121210212020212") (digits "12212002122120000202020")=true :=
  by decide +kernel

theorem throughEmpty {x : Tape} {n : Nat} (h : At x n Turn.endMark)
    (w : Window x n 174 (gate true).testBit) :
    At x (n+174) (train pulse (marker true) 2) := by
  have hp : Window x n 7 (gate true).testBit := fun j hj => w j (by omega)
  have hr : Window x (n+7) 167 (gate true >>> 7).testBit := by
    intro i hi
    rw [Nat.add_assoc,w _ (by omega),Nat.testBit_shiftRight]
  have z := soundFor lastFive_ok h hp beginZero
  exact verified (i:=0) checkEmpty z hr

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Keep
