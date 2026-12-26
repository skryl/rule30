import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionGeneric

/-!
The selector is the generated low digit and the value at the selected address is the independently computed high digit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

theorem slice (a : Mask) (m n : Nat) :
    march a three (3*m+n)=march (march a three (3*m)) three n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [←Nat.add_assoc,march,march,ih,three,three,show (3*m+n)%3=n%3 by omega]

def front : Bool → Bool → Mask
  | false,false => ⟨0xddcd5c5daefee8193333,0x32232a3a2510117e6cccc⟩
  | false,true => ⟨0x1a19ddae9e39c9c193333,0x5e6225161c6363e6cccc⟩
  | true,false => ⟨0x27340aa9724009feeddb,0x18cbf5568dbff6011224⟩
  | true,true => ⟨0x26685b341480fbdfeeddb,0x3d997a4cbeb7f042011224⟩

theorem front_ok : ∀u v,Decoder.scan (record u v) 100=front u v := by
  decide +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
