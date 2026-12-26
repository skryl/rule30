import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionAlign

/-!
Absolute calibration. The generated zero flag controls a first write that removes its own contribution, exposing the timing bit alone.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000
set_option exponentiation.threshold 8500

variable {x : Row} {Y : Bool → Row} {o d : Int} {t m k : Nat} {u v c b e : Bool}

theorem calibrated (p : Dual Y o d t u v c b k m) (r : Reaches k u v c b e) (i : Bool) :
    Pulse (frame (Y i) o d (epoch t (m+3))) 0 c b ((!e) ^^ i) := by
  obtain ⟨a,A,B⟩ := p.2
  have q := dateValue (m:=m+3) (p.1 false).2 r
  have g := raw (B 0)
  rw [Nat.zero_add,Nat.mul_zero,Nat.add_zero] at g
  have s : a=(!e) := g.symm.trans q
  subst a
  cases i
  · simpa only [Bool.xor_false] using B
  simpa only [Bool.xor_true] using A

theorem alignedNor (u v : Bool) : Reaches norCode u v true (isZero u v) (isZero u v) := by
  unfold Reaches
  change cycleN (pattern (expanded u v) norCode 44) 2852 % 2^6180 = _ % 2^6180
  rw [levels,Nat.mod_mod]

def disclosed (Y : Bool → Row) (o d : Int) (t m : Nat) (u v : Bool) :=
  let z := isZero u v
  ∀(i : Bool) (j : Nat),
    let y := frame (Y i) o d (epoch t (m+3)+(EpochFork.Bank.delay+12*j))
    let a := EpochFork.value (!i) j
    rail (Y i) o (t+195) (d+30)=z ∧
      ZeroStep y z (a ^^ z) ∧ Act (Carrier.ray y 1) 6185 a

theorem disclose (q : Dual Y o d t u v true (isZero u v) norCode m) :
    disclosed Y o d t m u v := by
  intro i j
  have p := controlled (calibrated q (alignedNor u v) i) j
  have g : ((!isZero u v) ^^ i)=((!i) ^^ isZero u v) := by
    cases i <;> cases isZero u v <;> rfl
  rw [g,xorPhase] at p
  refine ⟨(q.1 i).2.2.1 isZero,p,?_⟩
  have l := p.2.2.2.2.2
  rw [Bool.xor_assoc,Bool.xor_self,Bool.xor_false] at l
  exact l

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
