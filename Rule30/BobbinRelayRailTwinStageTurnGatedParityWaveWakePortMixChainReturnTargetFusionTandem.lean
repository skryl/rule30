import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionMenu

/-!
Two successive third-register writes use the same generated pair. Their control functions are AND and OR before applying the third-bit initialization.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def Tandem (x : Row) (u v w : Bool) :=
  let j := (↑(EpochFork.far u) : Int)
  Step x u v w ∧ Step (Carrier.ray x 6) u (!v) (w ^^ v) ∧
  Act (Carrier.ray x 1) j (w ^^ (u && v)) ∧
  Act (Carrier.ray x 7) j (w ^^ (u || v))

variable {x : Row} {Y : Bool → Row} {o d : Int} {t m k : Nat} {u v w : Bool}

theorem tandem (p : Pulse x 0 u v w) (j : Nat) :
    Tandem (Carrier.ray x (EpochFork.Bank.delay+12*j)) u v (EpochFork.value w j) := by
  have a := p (2*j)
  have b := p (2*j+1)
  rw [Nat.zero_add,pairPeriod,show 6*(2*j)=12*j by omega] at a
  rw [Nat.zero_add,EpochFork.Bank.count,pairPeriod,show 6*(2*j+1)=12*j+6 by omega,
    ←Nat.add_assoc, Carrier.add x (EpochFork.Bank.delay+12*j) 6] at b
  refine ⟨a,b,a.2.2,?_⟩
  have r := b.2.2
  change Act (Carrier.ray (Carrier.ray (Carrier.ray x (EpochFork.Bank.delay+12*j)) 6) 1)
    (↑(EpochFork.far u)) ((EpochFork.value w j ^^ v) ^^ (u && !v)) at r
  have g (e : Bool) : ((e ^^ v) ^^ (u && !v))=(e ^^ (u || v)) := by
    cases u <;> cases v <;> cases e <;> rfl
  rw [←Carrier.add,g] at r
  exact r

theorem tandemAt (p : Dual Y o d t u v u v k m) (r : Reaches k u v u v w)
    (i : Bool) (j : Nat) :
    Tandem (frame (Y i) o d (epoch t (m+3)+(EpochFork.Bank.delay+12*j)))
      u v (EpochFork.value (!i) j ^^ w) := by
  have z := tandem (calibrated p r i) j
  have g : ((!w) ^^ i)=((!i) ^^ w) := by cases i <;> cases w <;> rfl
  rw [g,xorPhase] at z
  rw [later]
  exact z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
