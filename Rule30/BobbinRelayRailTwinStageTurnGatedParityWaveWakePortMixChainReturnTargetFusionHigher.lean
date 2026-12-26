import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionFunctions
import Rule30.BobbinLogicTailPrimeEpochForkVisit

/-!
Every six ticks a generated selector gates a carry into the actual third protected digit, which triggers another physical update.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

open EpochFork.Bank

def Step (x : Row) (c d e : Bool) :=
  let j := (↑(EpochFork.far c):Int)
  Visit x c d e ∧ x (j-2)=(c && d) ∧
    Act (Carrier.ray x 1) j (e ^^ (c && d))

def Running (x : Row) (c d : Bool) :=
  ∃e,∀k,Step (Carrier.ray x (EpochFork.Bank.delay+6*k))
      c (EpochFork.Bank.count d e k).1 (EpochFork.Bank.count d e k).2

variable {x : Row} {c d e : Bool}

theorem step (v : Visit x c d e)
    (a : Transit.Wake.Armed x 12 (↑(EpochFork.far c))) : Step x c d e := by
  have t := v.writes
  rw [v.positions.2.2] at t
  exact ⟨v,t.2.1,action a.next t.2.2⟩

theorem higher (q : EpochFork.Holds x 122 (EpochFork.state c d)) : Running x c d := by
  obtain ⟨e,z⟩ := bank q
  refine ⟨e,?_⟩
  intro k
  apply step (z k)
  have l : 12*(EpochFork.far c-122)+12<EpochFork.Bank.delay+6*k := by
    cases c <;> unfold EpochFork.far EpochFork.Bank.delay EpochFork.Bank.wait EpochFork.lock <;>
      simp <;> omega
  have a := (EpochFork.reach q).arm (EpochFork.Bank.delay+6*k-12*(EpochFork.far c-122)) (by omega)
  rw [←Carrier.add,Nat.add_sub_cancel' (by omega)] at a
  exact a

theorem pairPeriod (d e : Bool) (k : Nat) :
    EpochFork.Bank.count d e (2*k)=(d,EpochFork.value e k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ,EpochFork.Bank.count,EpochFork.Bank.count,ih,EpochFork.value]
    cases d <;> cases e' : EpochFork.value e k <;> rfl

theorem alternate (r : Running x c d) :
    ∃e,∀k,Step (Carrier.ray x (EpochFork.Bank.delay+12*k)) c d (EpochFork.value e k) := by
  obtain ⟨e,g⟩ := r
  refine ⟨e,?_⟩
  intro k
  have z := g (2*k)
  rw [pairPeriod,show 6*(2*k)=12*k by omega] at z
  exact z

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
