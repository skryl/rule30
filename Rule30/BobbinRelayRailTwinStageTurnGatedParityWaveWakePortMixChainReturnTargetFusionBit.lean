import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionPaired

/-!
The timing bit gives opposite inputs and opposite computed results for every subsequent zero-conditioned write.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

def BitRun (Y : Bool → Row) (o d : Int) (t m : Nat) (u v : Bool) :=
  let z := isZero u v
  ∃e,∀(i : Bool) (j : Nat),
    let y := frame (Y i) o d (epoch t (m+3)+(EpochFork.Bank.delay+12*j))
    let a := EpochFork.value e j ^^ i
    rail (Y i) o (t+195) (d+30)=z ∧ ZeroStep y z a

variable {x : Row} {Y : Bool → Row} {o d : Int} {t k m : Nat} {u v e : Bool}

theorem xorPhase (e i : Bool) (j : Nat) :
    EpochFork.value (e ^^ i) j=(EpochFork.value e j ^^ i) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [EpochFork.value,EpochFork.value,ih]
    cases i <;> cases EpochFork.value e j <;> rfl

theorem controlled (p : Pulse (frame x o d t) 0 true (isZero u v) e) (j : Nat) :
    ZeroStep (frame x o d (t+(EpochFork.Bank.delay+12*j))) (isZero u v) (EpochFork.value e j) := by
  have a := p (2*j)
  rw [pairPeriod,Nat.zero_add,show 6*(2*j)=12*j by omega] at a
  rw [later]
  exact zeroStep a

theorem bitRun (q : Dual Y o d t u v true (isZero u v) k m) :
    BitRun Y o d t m u v := by
  obtain ⟨e,A,B⟩ := q.2
  refine ⟨e,?_⟩
  intro i j
  refine ⟨(q.1 i).2.2.1 isZero,?_⟩
  have p : Pulse (frame (Y i) o d (epoch t (m+3))) 0 true (isZero u v) (e ^^ i) := by
    cases i
    · simpa only [Bool.xor_false] using B
    simpa only [Bool.xor_true] using A
  have r := controlled p j
  rw [xorPhase] at r
  exact r

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
