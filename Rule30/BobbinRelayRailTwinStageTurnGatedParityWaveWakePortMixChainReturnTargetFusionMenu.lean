import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionCalibrate

/-!
All sixteen choices for the third digit preserve the two separate live inputs as address and payload.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Menu

def code : Nat → Nat
  | 0 => 0x8e38e38e38e38e38f9799e
  | 1 => 0x8e38e38e38e38e38cbb060
  | 2 => 0x8e38e38e38e38e3a573417
  | 3 => 0x8e38e38e38e38f2cd769b6
  | 4 => 0x8e38e38e38e38e38c99106
  | 5 => 0x8e38e38e38e38c3202adb4
  | 6 => 0x8e38e38e38e38e38ce63e6
  | 7 => 0x8e38e38e38e38ee63e2457
  | 8 => 0x8e38e38e38e3bddde872a9
  | 9 => 0x8e38e38e38e38d4bb7ccb8
  | 10 => 0x8e38e38e38e3ab5f893e57
  | 11 => 0x8e38e38e38e38cc1c7f4dc
  | 12 => 0x8e38e38e38e38ce1ba44bb
  | 13 => 0x8e38e38e38e38e309d7cd9
  | 14 => 0x8e38e38e38e38ca56526f9
  | _ => 0x8e38e38e38e38e38fab9a3

def stream (j : Nat) := code (j/4)

theorem valid : Packed.Good 64 (Packed.evaluate 64 stream) Packed.first Packed.second := by
  unfold Packed.Good
  decide +kernel

theorem routes (h : Nat) (l : h<16) :
    Routes (code h) 44 (fun u _ => u) (fun _ v => v) := by
  intro u v
  let j := 4*h+Packed.index u v
  have z : ∀k : Fin 16,∀a b : Bool,
      let i := 4*k.val+Packed.index a b
      i<64 ∧ Packed.first i=a ∧ Packed.second i=b ∧ i/4=k.val := by decide +kernel
  obtain ⟨a,b,c,d⟩ := z ⟨h,l⟩ u v
  have p := Packed.inspect (j:=j) a valid
  unfold j stream at p
  change Packed.first (4*h+Packed.index u v)=u at b
  change Packed.second (4*h+Packed.index u v)=v at c
  change (4*h+Packed.index u v)/4=h at d
  rw [b,c,d] at p
  exact p

def RowOk (h : Nat) := ∀u v, Reaches (code h) u v u v (h.testBit (Packed.index u v))

theorem row (h : Nat)
    (a : Reaches (code h) false false false false (h.testBit 0))
    (b : Reaches (code h) false true false true (h.testBit 1))
    (c : Reaches (code h) true false true false (h.testBit 2))
    (d : Reaches (code h) true true true true (h.testBit 3)) : RowOk h := by
  intro u v
  cases u <;> cases v
  · exact a
  · exact b
  · exact c
  exact d

theorem link (a b c i n j : Nat) (p : cycleN a i=b) (q : cycleN b n=c)
    (r : i+n=j) : cycleN a j=c := by rw [←r,cycleAdd,p,q]

theorem close (k : Nat) (u v e : Bool) (a b : Nat)
    (s : pattern (expanded u v) k 44=a) (p : cycleN a (cycles u)=b)
    (q : b%2^(span u)=(EpochFork.Bank.word u v e >>> 6)%2^(span u)) :
    Reaches k u v u v e := by
  unfold Reaches
  rw [s,p,q]

end Menu

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
