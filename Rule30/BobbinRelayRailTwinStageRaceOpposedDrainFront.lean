import Rule30.BobbinRelayRailTwinStageRaceOpposedDrain

/-! When the rear is positive the forward marker is cleared and the gain is 12. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Drain
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 60000000
set_option maxRecDepth 14000

def path0 : Forward.Track := [
  ⟨1,2,digits "021221200212002",digits "202120202"⟩,
  ⟨7,5,digits "212020212121210",digits "02021212202"⟩,
  ⟨1,2,digits "002021221200212",digits "20212212122"⟩,
  ⟨25,19,digits "120202121212102",digits "012201212"⟩,
  ⟨1,2,digits "020212212002120",digits "20212002"⟩,
  ⟨7,5,digits "102120202121212",digits "02021200212"⟩,
  ⟨1,2,digits "120020212212002",digits "20212222012"⟩,
  ⟨25,19,digits "021202021212121",digits "012200212"⟩,
  ⟨1,2,digits "200202122120021",digits "202120202"⟩,
  ⟨25,17,digits "212020212121210",digits "121212001"⟩,
  ⟨5,6,digits "212121210212020",digits "222021220"⟩,
  ⟨1,1,digits "221200212002021",digits "0202002020"⟩,
  ⟨7,6,digits "020212121210212",digits "12121202020"⟩,
  ⟨1,1,digits "021221200212002",digits "12212001212"⟩,
  ⟨7,8,digits "212020212121210",digits "020001212"⟩,
  ⟨1,2,digits "002021221200212",digits "202020202"⟩,
  ⟨25,19,digits "120202121212102",digits "0122012"⟩,
  ⟨5,3,digits "121212102120202",digits "1201212212"⟩,
  ⟨5,6,digits "102120202121212",digits "2012122012"⟩,
  ⟨5,4,digits "202121212102120",digits "020202120202"⟩,
  ⟨1,2,digits "212212002120020",digits "202121212220"⟩,
  ⟨25,19,digits "021212121021202",digits "01220002020"⟩,
  ⟨1,2,digits "122120021200202",digits "20212121222"⟩,
  ⟨7,5,digits "202021212121021",digits "020212002122"⟩,
  ⟨1,2,digits "202122120021200",digits "202122220122"⟩,
  ⟨25,19,digits "020212121210212",digits "012200212"⟩]

theorem cert0 :
    Forward.inspect pulse (Turn.lead false) path0 bits 0 pulse (Turn.lead false)=true :=
  by decide +kernel

def path1 : Forward.Track := [
  ⟨1,2,digits "021221200212002",digits "20212002"⟩,
  ⟨7,5,digits "212020212121210",digits "02021200212"⟩,
  ⟨1,2,digits "002021221200212",digits "20212222012"⟩,
  ⟨25,19,digits "120202121212102",digits "012200212"⟩,
  ⟨1,2,digits "020212212002120",digits "202120202"⟩,
  ⟨7,5,digits "102120202121212",digits "02021212202"⟩,
  ⟨1,2,digits "120020212212002",digits "20212212122"⟩,
  ⟨25,19,digits "021202021212121",digits "012201212"⟩,
  ⟨1,2,digits "200202122120021",digits "20212002"⟩,
  ⟨25,17,digits "212020212121210",digits "121212000"⟩,
  ⟨5,6,digits "212121210212020",digits "222021212"⟩,
  ⟨1,1,digits "221200212002021",digits "0202002122"⟩,
  ⟨7,6,digits "020212121210212",digits "1212120200"⟩,
  ⟨1,1,digits "021221200212002",digits "12212001212"⟩,
  ⟨7,8,digits "212020212121210",digits "020001212"⟩,
  ⟨1,2,digits "002021221200212",digits "202020202"⟩,
  ⟨25,19,digits "120202121212102",digits "0122012"⟩,
  ⟨5,3,digits "121212102120202",digits "1201212212"⟩,
  ⟨5,6,digits "102120202121212",digits "2012122012"⟩,
  ⟨5,4,digits "202121212102120",digits "020202120202"⟩,
  ⟨1,2,digits "212212002120020",digits "202121212220"⟩,
  ⟨25,19,digits "021212121021202",digits "01220002020"⟩,
  ⟨1,2,digits "122120021200202",digits "20212121222"⟩,
  ⟨7,5,digits "202021212121021",digits "020212002122"⟩,
  ⟨1,2,digits "202122120021200",digits "202122220122"⟩,
  ⟨25,19,digits "020212121210212",digits "012200212"⟩]

theorem cert1 :
    Forward.inspect pulse (Turn.lead false) path1 bits 0 pulse (Turn.lead true)=true :=
  by decide +kernel

theorem throughFront {x : Tape} {i n : Nat} {a : Bool} (hn : 2≤n)
    (h : Primed x n pulse (15*i) (Turn.lead a)) (w : Window x n 268 bits.testBit) :
    Primed x (n+268) pulse (15*(i+12)) (Turn.lead false) := by
  cases a
  · exact Turn.advance hn cert0 rfl rfl h w
  · exact Turn.advance hn cert1 rfl rfl h w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Drain
