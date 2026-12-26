import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionPlain

/-!
Verify the command table entries 1 through 5 for all four possible registers.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Menu
set_option maxHeartbeats 200000000

run_elab proveCase 1
run_elab proveCase 2
run_elab proveCase 3
run_elab proveCase 4
run_elab proveCase 5

end Menu

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
