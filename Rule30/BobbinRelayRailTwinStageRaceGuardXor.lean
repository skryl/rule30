import Rule30.BobbinRelayRailTwinStageRaceGuardBranch

/-!
The XOR result also serves as an active-low reset port for SET.
The following comparison only changes that cell at tick three.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


def low := (Repeat.manyBits ((pulse.reverse.take 3).reverse) setBits) ^^^ 8
def trail := (train pulse [] 9).take 132

theorem lowTable :
    examine 193 low ((pulse.reverse.take 3).reverse ++ [cold]) (pulse.reverse.drop 3)
      (trail.reverse ++ Turn.lead true)=true := by
  decide +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Race.Guard
