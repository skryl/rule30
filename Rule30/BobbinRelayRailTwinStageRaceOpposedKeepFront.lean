import Rule30.BobbinRelayRailTwinStageRaceOpposedKeep

/-! When the rear is positive the forward marker is cleared and the gain is 8. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Keep
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 14000

def path0 : Forward.Track := [
  ⟨5,3,digits "121210212020212",digits "12012121212"⟩,
  ⟨5,6,digits "212020212121210",digits "20121221212"⟩,
  ⟨5,4,digits "212121210212020",digits "020202120121"⟩,
  ⟨1,2,digits "221200212002021",digits "202121212201"⟩,
  ⟨25,19,digits "121212102120202",digits "01220002020"⟩,
  ⟨5,3,digits "102120202121212",digits "120121212121"⟩,
  ⟨5,6,digits "202121212102120",digits "201212212121"⟩,
  ⟨5,4,digits "212102120202121",digits "020202120121"⟩,
  ⟨1,2,digits "002120020212212",digits "202121212201"⟩,
  ⟨25,19,digits "121021202021212",digits "01220002020"⟩,
  ⟨5,3,digits "202021212121021",digits "120121212121"⟩,
  ⟨5,6,digits "212121021202021",digits "201212212121"⟩,
  ⟨5,4,digits "021202021212121",digits "020202120121"⟩,
  ⟨5,8,digits "021212121021202",digits "1212120202"⟩,
  ⟨5,6,digits "121021202021212",digits "2020202020"⟩,
  ⟨5,4,digits "202021212121021",digits "0200212002"⟩,
  ⟨1,2,digits "202122120021200",digits "20200212020"⟩,
  ⟨25,19,digits "020212121210212",digits "012200212"⟩]

theorem cert0 :
    Forward.inspect pulse (Turn.lead false) path0 bits 0 pulse (Turn.lead false)=true :=
  by decide +kernel

def path1 : Forward.Track := [
  ⟨5,3,digits "121210212020212",digits "120121221212"⟩,
  ⟨5,6,digits "212020212121210",digits "2012122012"⟩,
  ⟨5,4,digits "212121210212020",digits "020202120202"⟩,
  ⟨1,2,digits "221200212002021",digits "202121212220"⟩,
  ⟨25,19,digits "121212102120202",digits "01220002020"⟩,
  ⟨5,3,digits "102120202121212",digits "120121212121"⟩,
  ⟨5,6,digits "202121212102120",digits "201212212121"⟩,
  ⟨5,4,digits "212102120202121",digits "020202120121"⟩,
  ⟨1,2,digits "002120020212212",digits "202121212201"⟩,
  ⟨25,19,digits "121021202021212",digits "01220002020"⟩,
  ⟨5,3,digits "202021212121021",digits "120121212121"⟩,
  ⟨5,6,digits "212121021202021",digits "201212212121"⟩,
  ⟨5,4,digits "021202021212121",digits "020202120121"⟩,
  ⟨5,8,digits "021212121021202",digits "1212120202"⟩,
  ⟨5,6,digits "121021202021212",digits "2020202020"⟩,
  ⟨5,4,digits "202021212121021",digits "0200212002"⟩,
  ⟨1,2,digits "202122120021200",digits "20200212020"⟩,
  ⟨25,19,digits "020212121210212",digits "012200212"⟩]

theorem cert1 :
    Forward.inspect pulse (Turn.lead false) path1 bits 0 pulse (Turn.lead true)=true :=
  by decide +kernel

theorem throughFront {x : Tape} {i n : Nat} {a : Bool} (hn : 2≤n)
    (h : Primed x n pulse (15*i) (Turn.lead a)) (w : Window x n 174 bits.testBit) :
    Primed x (n+174) pulse (15*(i+8)) (Turn.lead false) := by
  cases a
  · exact Turn.advance hn cert0 rfl rfl h w
  · exact Turn.advance hn cert1 rfl rfl h w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Keep
