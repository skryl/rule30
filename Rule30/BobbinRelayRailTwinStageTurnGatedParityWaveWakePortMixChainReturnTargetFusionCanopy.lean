import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionColumn

/-!
Convergence, fourth-register identification and all twenty-four drive bits from a finite checked return.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

set_option maxHeartbeats 1000000000
set_option maxRecDepth 50000
set_option exponentiation.threshold 6000000
namespace Fourth
open Rule30.Transit.Wake (Rail)

def Checked (c : Bool) (w : Nat) :=
  let n := address c
  w%2^EpochFork.Bank.width=EpochFork.Bank.word c false false ∧
  EpochFork.Lit n w EpochFork.Bank.width 24 ∧ EpochFork.Returns n w 24 ∧
  (∀b : Bool, EpochFork.Cert (n+1) (EpochFork.extra n w b) n 24) ∧
  ∀i : Fin 24, let y := EpochFork.motion (EpochFork.exactBand n w) i.val
    y.mask.testBit (n-2)=true ∧ y.bits.testBit (n-2)=(pulses c).testBit i.val

def near : Nat := fourth_prefix% 0

theorem near_ok : Checked false near := by
  unfold Checked EpochFork.Lit EpochFork.Returns EpochFork.Covers EpochFork.Cert
  decide +kernel

end Fourth

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
