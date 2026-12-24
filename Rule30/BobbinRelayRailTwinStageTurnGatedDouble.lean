import Rule30.BobbinRelayRailTwinStageTurnGatedRearGrid

/-!
A common stem for a two-ended transfer. One transition stores a new
rear marker and a rotation of the clock. It preserves the entire
rear count, including zero.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Double
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 260000000

def stem : Nat := 0x14971d0890498813532899f2f76fb8760
def clock := digits "210212020212121"
def stopMark := digits "21021202210202002120202"
def suffix (c : Bool) : Nat :=
  if c then 0x18586bb426b69601de27abb3c9361171d830b0d7684d7f4b1026a65133e5eedf70efe1
  else 0x18586bb426b69601de27abb3c9361171d830b0d7684d7f4b1026a65133e5eedf70ec18
def marker (c : Bool) :=
  if c then digits "02021212121212" else digits "22210221020222120"

private def rise : Route := [
  ⟨7,digits "121210212020212",0,digits "0021221202000221212221"⟩,
  ⟨7,digits "212020212121210",0,digits "0221202022121212212002"⟩,
  ⟨3,digits "002021221200212",0,digits "1212120221200212121212"⟩,
  ⟨27,digits "120202121212102",0,digits "122221200021221200212212"⟩,
  ⟨3,digits "020212212002120",0,digits "022102222212020212002210"⟩,
  ⟨27,digits "202021212121021",0,digits "20202212121212121221210221"⟩,
  ⟨3,digits "202122120021200",0,digits "202121212121212121221212121"⟩,
  ⟨9,digits "021202021212121",0,digits "02120202212121210212002122120"⟩,
  ⟨3,digits "200202122120021",0,digits "200202121212121210222212020212"⟩,
  ⟨27,digits "212020212121210",1,digits "22102210020212100202"⟩,
  ⟨7,digits "212121210212020",0,digits "212100202121221200221"⟩,
  ⟨7,digits "210212020212121",0,digits "21021202210202002120202"⟩]

private theorem before : accepts clock stopMark rise stem pulse endMark=true := by
  decide +kernel

variable {x : Tape} {n i j : Nat} {c : Bool}

theorem runs (h : At x n (train pulse endMark j)) (w : Window x n 130 stem.testBit) :
    At x (n+130) (train clock stopMark (j+1)) :=
  verified before h w

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Double
