import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionEqual

/-!
A sixty-tick phase choice gives opposite values on the third digit at every six-tick visit, while preserving the two controls.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000


def Pulse (x : Row) (m : Nat) (c d e : Bool) :=
  ∀k, Step (Carrier.ray x (m+(EpochFork.Bank.delay+6*k))) c (EpochFork.Bank.count d e k).1 (EpochFork.Bank.count d e k).2

variable {x y : Row} {c d e : Bool}

theorem shiftCount (d e : Bool) (k : Nat) : EpochFork.Bank.count d e (10+k)=EpochFork.Bank.count d (!e) k := by
  induction k with
  | zero => cases d <;> cases e <;> rfl
  | succ k ih => rw [←Nat.add_assoc,EpochFork.Bank.count,EpochFork.Bank.count,ih]

theorem raw (q : Step x c d e) : x (↑(EpochFork.far c))=e := by
  have h := q.1.data.2
  rw [q.1.positions.2.2] at h
  exact h

theorem tilt (p : Carrier.Agree 6185 x y) (a : EpochFork.Holds x 122 (EpochFork.state c d))
    (b : EpochFork.Holds y 122 (EpochFork.state c d)) :
    ∃e,Pulse x 60 c d (!e) ∧ Pulse y 0 c d e := by
  obtain ⟨e,u⟩ := higher a
  obtain ⟨f,v⟩ := higher b
  have g : e=f :=
    (raw (u 0)).symm.trans ((p.after _ _ (by cases c <;> decide)).trans (raw (v 0)))
  subst f
  refine ⟨e,?_,fun k => by rw [Nat.zero_add];exact v k⟩
  intro k
  have h := u (10+k)
  rw [shiftCount,show EpochFork.Bank.delay+6*(10+k)=60+(EpochFork.Bank.delay+6*k) by omega] at h
  exact h

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
