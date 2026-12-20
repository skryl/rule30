import Rule30.BobbinRelayRailTwinStageRaceOpposedTwice

/-! The adapter adds 40 forward periods in both cases. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Twice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 80000000
set_option maxRecDepth 16000

def path : Forward.Track := [
  ⟨1,2,digits "021221200212002",digits "202120202"⟩,
  ⟨7,5,digits "212020212121210",digits "02021212202"⟩,
  ⟨1,2,digits "002021221200212",digits "20212212122"⟩,
  ⟨25,19,digits "120202121212102",digits "012201212"⟩,
  ⟨1,2,digits "020212212002120",digits "20212002"⟩,
  ⟨7,5,digits "102120202121212",digits "02021200212"⟩,
  ⟨1,2,digits "120020212212002",digits "20212222012"⟩,
  ⟨25,19,digits "021202021212121",digits "012200212"⟩,
  ⟨1,2,digits "200202122120021",digits "202120202"⟩,
  ⟨7,5,digits "121021202021212",digits "02021212202"⟩,
  ⟨1,2,digits "021200202122120",digits "20212212122"⟩,
  ⟨25,19,digits "210212020212121",digits "012201212"⟩,
  ⟨1,2,digits "212002021221200",digits "20212002"⟩,
  ⟨7,5,digits "121210212020212",digits "02021200212"⟩,
  ⟨1,2,digits "200212002021221",digits "20212222012"⟩,
  ⟨25,19,digits "212102120202121",digits "012200212"⟩,
  ⟨1,2,digits "002120020212212",digits "202120202"⟩,
  ⟨7,5,digits "121212102120202",digits "02021212202"⟩,
  ⟨1,2,digits "212002120020212",digits "20212212122"⟩,
  ⟨25,19,digits "212121021202021",digits "012201212"⟩,
  ⟨1,2,digits "120021200202122",digits "20212002"⟩,
  ⟨7,5,digits "021212121021202",digits "02021200212"⟩,
  ⟨1,2,digits "122120021200202",digits "20212222012"⟩,
  ⟨25,19,digits "212121210212020",digits "012200212"⟩,
  ⟨1,2,digits "221200212002021",digits "202120202"⟩,
  ⟨7,5,digits "020212121210212",digits "02021212202"⟩,
  ⟨1,2,digits "021221200212002",digits "20212212122"⟩,
  ⟨25,19,digits "202121212102120",digits "012201212"⟩,
  ⟨1,2,digits "212212002120020",digits "20212002"⟩,
  ⟨7,5,digits "120202121212102",digits "02021200212"⟩,
  ⟨1,2,digits "020212212002120",digits "20212222012"⟩,
  ⟨25,19,digits "202021212121021",digits "012200212"⟩,
  ⟨1,2,digits "202122120021200",digits "202120202"⟩,
  ⟨7,5,digits "021202021212121",digits "02021212202"⟩,
  ⟨1,2,digits "200202122120021",digits "20212212122"⟩,
  ⟨25,19,digits "212020212121210",digits "012201212"⟩,
  ⟨1,2,digits "002021221200212",digits "20212002"⟩,
  ⟨7,5,digits "210212020212121",digits "02021200212"⟩,
  ⟨1,2,digits "212002021221200",digits "20212222012"⟩,
  ⟨25,19,digits "102120202121212",digits "012200212"⟩,
  ⟨1,2,digits "120020212212002",digits "202120202"⟩,
  ⟨7,5,digits "212102120202121",digits "02021212202"⟩,
  ⟨1,2,digits "002120020212212",digits "20212212122"⟩,
  ⟨25,19,digits "121021202021212",digits "012201212"⟩,
  ⟨1,2,digits "021200202122120",digits "20212002"⟩,
  ⟨7,5,digits "212121021202021",digits "02021200212"⟩,
  ⟨1,2,digits "120021200202122",digits "20212222012"⟩,
  ⟨25,19,digits "121210212020212",digits "012200212"⟩,
  ⟨1,2,digits "200212002021221",digits "202120202"⟩,
  ⟨7,5,digits "212121210212020",digits "02021212202"⟩,
  ⟨1,2,digits "221200212002021",digits "20212212122"⟩,
  ⟨25,19,digits "121212102120202",digits "012201212"⟩,
  ⟨1,2,digits "212002120020212",digits "20212002"⟩,
  ⟨7,5,digits "202121212102120",digits "02021200212"⟩,
  ⟨1,2,digits "212212002120020",digits "20212222012"⟩,
  ⟨25,19,digits "021212121021202",digits "012200212"⟩,
  ⟨1,2,digits "122120021200202",digits "202120202"⟩,
  ⟨7,5,digits "202021212121021",digits "02021212202"⟩,
  ⟨1,2,digits "202122120021200",digits "20212212122"⟩,
  ⟨25,19,digits "020212121210212",digits "012201212"⟩,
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

theorem cert :
    Forward.inspect pulse (Turn.lead false) path bits 0 pulse (Turn.lead false)=true :=
  by decide +kernel

theorem advance {x : Tape} {i n : Nat} (hn : 2≤n)
    (h : Primed x n pulse (15*i) (Turn.lead false)) (w : Window x n 898 bits.testBit) :
    Primed x (n+898) pulse (15*(i+40)) (Turn.lead false) := Turn.advance hn cert rfl rfl h w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Opposed.Twice
