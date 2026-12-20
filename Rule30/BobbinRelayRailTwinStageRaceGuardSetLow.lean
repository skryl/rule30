import Rule30.BobbinRelayRailTwinStageRaceGuard

/-! Forward certificate for gain 9. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 250000000
set_option maxRecDepth 16000

namespace SetLow

def strip0 : Forward.Track := [
  ⟨1,2,(digits "021221200212002"),(digits "202120202")⟩,
  ⟨25,17,(digits "202121212102120"),(digits "121212001")⟩,
  ⟨1,3,(digits "212212002120020"),(digits "21200002")⟩,
  ⟨7,6,(digits "120202121212102"),(digits "012120200")⟩,
  ⟨5,3,(digits "121212102120202"),(digits "12002122020")⟩,
  ⟨5,6,(digits "102120202121212"),(digits "2021220212")⟩,
  ⟨5,4,(digits "202121212102120"),(digits "0200121212")⟩,
  ⟨1,2,(digits "212212002120020"),(digits "2020122012")⟩,
  ⟨7,8,(digits "120202121212102"),(digits "000202020")⟩,
  ⟨1,3,(digits "020212212002120"),(digits "12122202")⟩,
  ⟨7,5,(digits "102120202121212"),(digits "02021201212")⟩,
  ⟨1,3,(digits "120020212212002"),(digits "200212002")⟩,
  ⟨7,8,(digits "212102120202121"),(digits "22201220")⟩,
  ⟨1,1,(digits "002120020212212"),(digits "020201222")⟩,
  ⟨7,6,(digits "121212102120202"),(digits "121212121212")⟩,
  ⟨1,1,(digits "212002120020212"),(digits "122120021221")⟩]

theorem strip0_ok : Forward.inspect (digits "212002120020212") (digits "122120021221")
    strip0 (setBits >>> 0) 0 pulse (digits "012200212")=true := by
  decide +kernel

def strip1 : Forward.Track := [
  ⟨7,8,(digits "202121212102120"),(digits "020012202121")⟩,
  ⟨1,2,(digits "212212002120020"),(digits "202012220122")⟩,
  ⟨25,19,(digits "021212121021202"),(digits "0122002122")⟩,
  ⟨1,2,(digits "122120021200202"),(digits "202120202")⟩,
  ⟨7,5,(digits "202021212121021"),(digits "02021212202")⟩,
  ⟨1,2,(digits "202122120021200"),(digits "20212212122")⟩,
  ⟨25,19,pulse,(digits "012201212")⟩]

theorem strip1_ok : Forward.inspect pulse (digits "012201212")
    strip1 (setBits >>> 114) 78 (digits "212002120020212") (digits "122120021221")=true := by
  decide +kernel

def route : Forward.Track := (strip0++strip1)

theorem checked : Forward.inspect pulse (Turn.lead true) route setBits 0 pulse (Turn.lead false)=true :=
  (Forward.join strip0_ok
    strip1_ok)

theorem active {x : Tape} {n i : Nat} (hn : 2≤n)
    (h : Primed x n pulse (15*i) (Turn.lead false)) (w : Window x n 195 set) :
    Primed x (n+195) pulse (15*(i+9)) (Turn.lead true) :=
  Turn.advance hn checked rfl rfl h w

end SetLow

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
