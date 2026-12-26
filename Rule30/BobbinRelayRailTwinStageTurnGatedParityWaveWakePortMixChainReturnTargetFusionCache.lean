import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionSlice

/-!
The selector is the generated low digit and the value at the selected address is the independently computed high digit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def start0 : Bool → Bool → Mask
  | false,false => ⟨0x448f84454d9739d9f94853,0xbb707bbab268c62606b7ac⟩
  | false,true => ⟨0xa5c442a9e98cc94df94853,0x5a3bbd56167336b206b7ac⟩
  | true,false => ⟨0x1f615e8b1fadfc89934053,0x9ea174e05203766cbfac⟩
  | true,true => ⟨0x1e35671fd55a76ffd934053,0x21ca98e02aa5890026cbfac⟩

theorem ready : ∀u v,march (front u v) (translate 12166) 9=start0 u v := by
  decide +kernel

def start1 : Bool → Bool → Mask
  | false,false => ⟨0x807a5087efb09778ea3313a1d35b,0x17f85af78104f688715ccec5e2ca4⟩
  | false,true => ⟨0x95f11b6789a3428ea3313a1d35b,0x6a0ee498765cbd715ccec5e2ca4⟩
  | true,false => ⟨0xac1c552f0c4c33c8c7313a1d35b,0x353e3aad0f3b3cc3738cec5e2ca4⟩
  | true,true => ⟨0x3b2383f012fb30c8c7313a1d35b,0x3fc4dc7c0fed04cf3738cec5e2ca4⟩

theorem tick1 : ∀u v,march (start0 u v) three 39=start1 u v := by
  decide +kernel

def start2 : Bool → Bool → Mask
  | false,false => ⟨0x5aaac54f8dce8a1f730df1fe47036833,0x25553ab0723175e08cf20e01b8fc97cc⟩
  | false,true => ⟨0x1453e78bef54a1f730df1fe47036833,0xebac187410ab5e08cf20e01b8fc97cc⟩
  | true,false => ⟨0xa9629ef2f9c3e55169b0df1fe47036833,0x569d610d063c1aae964f20e01b8fc97cc⟩
  | true,true => ⟨0x2311abd90fdb5169b0df1fe47036833,0x1dcee5426f024ae964f20e01b8fc97cc⟩

theorem tick2 : ∀u v,march (start1 u v) three 39=start2 u v := by
  decide +kernel

def start3 : Bool → Bool → Mask
  | false,false => ⟨0xf187da935f6229dc55a781f89b4c7313a1d35b,0x10e78256ca09dd623aa587e0764b38cec5e2ca4⟩
  | false,true => ⟨0x12d4e3800729dc55a781f89b4c7313a1d35b,0xd2b1c7ff8d623aa587e0764b38cec5e2ca4⟩
  | true,false => ⟨0x7a50ee54e9f6c0aeb76bf1b109b4c7313a1d35b,0x5af11ab16093f5148940e4ef64b38cec5e2ca4⟩
  | true,true => ⟨0x74732c7be0aeb76bf1b109b4c7313a1d35b,0x8b8cd3841f5148940e4ef64b38cec5e2ca4⟩

theorem tick3 : ∀u v,march (start2 u v) three 39=start3 u v := by
  decide +kernel

theorem finish : ∀u v,Verified (march (start3 u v) three 39) u v := by
  unfold Verified
  decide +kernel

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
