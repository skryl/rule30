import Rule30.BobbinRelayRailTwinStageLatch

namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Latch
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000


set_option maxRecDepth 24000
set_option maxHeartbeats 240000000
def length132 := train pulse [] 132

theorem cleared : examine 2930 special [] (train pulse [] 4).reverse
    (length132.reverse ++ Stage.marker true)=true := by decide +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Latch
