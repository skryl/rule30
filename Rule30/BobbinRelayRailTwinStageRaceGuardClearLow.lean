import Rule30.BobbinRelayRailTwinStageRaceGuard

/-! Forward certificate for gain 9. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 250000000
set_option maxRecDepth 16000

namespace ClearLow

def strip0 : Forward.Track := [
  ⟨1,2,(digits "021221200212002"),(digits "202120202")⟩,
  ⟨7,5,(digits "212020212121210"),(digits "02021212202")⟩,
  ⟨1,2,(digits "002021221200212"),(digits "20212212122")⟩,
  ⟨25,19,(digits "120202121212102"),(digits "012201212")⟩,
  ⟨1,2,(digits "020212212002120"),(digits "20212002")⟩,
  ⟨7,5,(digits "102120202121212"),(digits "02021200212")⟩,
  ⟨1,2,(digits "120020212212002"),(digits "20212222012")⟩,
  ⟨7,8,(digits "212102120202121"),(digits "002020202")⟩,
  ⟨1,3,(digits "002120020212212"),(digits "02001212")⟩,
  ⟨7,5,(digits "121212102120202"),(digits "0212121212")⟩,
  ⟨1,3,(digits "212002120020212"),(digits "202020202")⟩,
  ⟨7,6,(digits "202121212102120"),(digits "020002020")⟩,
  ⟨1,2,(digits "212212002120020"),(digits "121212020")⟩,
  ⟨7,6,(digits "120202121212102"),(digits "1212220212")⟩,
  ⟨1,3,(digits "020212212002120"),(digits "0202121212")⟩,
  ⟨25,19,(digits "202021212121021"),(digits "22201220")⟩]

theorem strip0_ok : Forward.inspect (digits "202021212121021") (digits "22201220")
    strip0 (clearBits >>> 0) 0 pulse (digits "012200212")=true := by
  decide +kernel

def strip1 : Forward.Track := [
  ⟨1,1,(digits "202122120021200"),(digits "020201222")⟩,
  ⟨7,6,(digits "021202021212121"),(digits "121212121212")⟩,
  ⟨5,5,(digits "021212121021202"),(digits "12120001220")⟩,
  ⟨5,6,(digits "121021202021212"),(digits "2020212212")⟩,
  ⟨5,4,(digits "202021212121021"),(digits "020021221200")⟩,
  ⟨1,2,(digits "202122120021200"),(digits "202002020202")⟩,
  ⟨25,19,pulse,(digits "012200212")⟩]

theorem strip1_ok : Forward.inspect pulse (digits "012200212")
    strip1 (clearBits >>> 132) 92 (digits "202021212121021") (digits "22201220")=true := by
  decide +kernel

def route : Forward.Track := (strip0++strip1)

theorem checked : Forward.inspect pulse (Turn.lead false) route clearBits 0 pulse (Turn.lead false)=true :=
  (Forward.join strip0_ok
    strip1_ok)

theorem active {x : Tape} {n i : Nat} (hn : 2≤n)
    (h : Primed x n pulse (15*i) (Turn.lead false)) (w : Window x n 195 clear) :
    Primed x (n+195) pulse (15*(i+9)) (Turn.lead false) :=
  Turn.advance hn checked rfl rfl h w

end ClearLow

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
