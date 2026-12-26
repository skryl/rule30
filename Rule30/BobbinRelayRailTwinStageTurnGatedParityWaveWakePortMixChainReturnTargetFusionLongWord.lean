import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionLong

/-!
The 30002 precharge has a 40-tick periodic extension through every ray read by the four-digit bank. Only one new permanently low guard occurs along this extension.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

set_option exponentiation.threshold 6000000
set_option maxHeartbeats 1000000000
set_option maxRecDepth 50000

namespace Long

def known (w : Nat) : Mask := ⟨w,(2^size-1) ^^^ w⟩

def lit (w : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => lit w k ||| (Decoder.scan (known w) k).ones

def VerifiedWord (z : Nat) :=
  let y := Decoder.scan (known z) 20
  let a := Decoder.scan (known z) 40
  z%2^width=expanded false false ∧
    (a.ones ||| a.zeros)%2^size=2^size-1 ∧ a.ones%2^size=z ∧
    (y.ones ||| y.zeros)%2^(guardBit+1)=2^(guardBit+1)-1 ∧
    y.ones%2^guardBit=z%2^guardBit ∧
    y.ones.testBit guardBit=true ∧ z.testBit guardBit=false ∧
    (lit z 40 ||| (2^(width-1)-1) ||| 2^(guardBit-1))%2^(size-1)=2^(size-1)-1

def data : Nat := long_prefix% 0

theorem checked : VerifiedWord data := by
  unfold VerifiedWord
  decide +kernel

end Long

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
