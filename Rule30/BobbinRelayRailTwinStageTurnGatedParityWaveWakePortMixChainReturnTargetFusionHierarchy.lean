import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionFrame
import Rule30.BobbinLogicTailPrimeEpochForkAddress

/-!
The installed selector changes persistent addresses. Every settled digit subsequently drives an actual local update.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

open EpochFork.Registers

def Act (x : Row) (j : Int) (d : Bool) :=
  x j=d ∧ Carrier.ray x 1 (j+2)=(!d) ∧
    Carrier.ray x 2 (j+3)=(d && !Carrier.ray x 1 (j+3))

def Registers (x : Row) (c d : Bool) :=
  EpochFork.Registers.slot x 0=9 ∧ EpochFork.Registers.slot x 1=↑(EpochFork.address c) ∧ EpochFork.Registers.slot x 2=↑(EpochFork.far c) ∧
  (∀i,EpochFork.Registers.slot x i<EpochFork.Registers.slot x (i+1)) ∧ x (EpochFork.Registers.slot x 1)=d ∧
  (∀q,Act (Carrier.ray x (12+6*q)) (EpochFork.Registers.slot x 1) (EpochFork.value d q)) ∧
  ∀(m first : Nat) (w : Tape),∃q,first≤q ∧ ∀k i,i<m →
    Act (Carrier.ray x (3*(q+2^m*k))) (EpochFork.Registers.slot x i) (w i)

variable {x : Row} {c d : Bool} {p t : Nat} {j : Int}

theorem action (a : Transit.Wake.Armed x p j) (v : x j=d) : Act x j d := by
  have q := a.copy 0
  have r := a.control 0
  rw [Transit.Wake.start,v] at q r
  exact ⟨v,q,r⟩

theorem uses (q : EpochFork.Holds x 122 (EpochFork.state c d)) (n : Nat) :
    EpochFork.Holds (Carrier.ray x (12+6*n)) 122 (EpochFork.state c (EpochFork.value d n)) := by
  induction n with
  | zero => exact EpochFork.repeats q 1
  | succ n ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,Carrier.add,EpochFork.value]
    exact EpochFork.cycle ih

theorem triggered (q : EpochFork.Holds x 122 (EpochFork.state c d)) : Registers x c d := by
  have seed := EpochFork.seed q.restart
  obtain ⟨j,k,l,r⟩ := q.locate
  refine ⟨j,k,l,seed.next,r,?_,?_⟩
  · intro i
    have b := uses q i
    rw [k]
    apply action ((EpochFork.first q).2.arm _ (by omega))
    obtain ⟨_,p,_,e⟩ := b.locate
    rwa [p] at e
  intro m first w
  let b := first+EpochFork.Registers.delay (EpochFork.Registers.rate m)+EpochFork.Registers.rate m+1
  obtain ⟨u,h,z⟩ := seed.wide m b w
  refine ⟨u,by unfold b at h;omega,?_⟩
  intro k i p
  let t := 3*(u+2^m*k)
  have a := EpochFork.Registers.delay.mono (Nat.le_of_lt p)
  have y : EpochFork.Registers.rate i≤EpochFork.Registers.rate m := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) (by omega))
  have f := (seed.ready i).2.2.arm (t-EpochFork.Registers.delay (EpochFork.Registers.rate i)) (by unfold t b at *;omega)
  rw [←Carrier.add,Nat.add_sub_cancel' (show EpochFork.Registers.delay (EpochFork.Registers.rate i)≤t by unfold t b at *;omega)] at f
  exact action f (z k i p)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
