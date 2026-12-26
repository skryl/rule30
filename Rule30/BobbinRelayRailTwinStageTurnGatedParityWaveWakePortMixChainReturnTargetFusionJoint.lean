import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionPass
import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionCrown

/-!
All four protected addresses in the same physical phase. The fourth control tests the lower three registers jointly at offsets three, four and nine.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Fourth

def Joint (x : Row) (c d e : Bool) :=
  EpochFork.Holds x EpochFork.Bank.width (EpochFork.Bank.word c d e) ∧ Settled x c d e

def instant (t m : Nat) := epoch t (m+3)+EpochFork.Bank.delay

variable {x : Row} {Y : Bool → Row} {o a : Int} {t m k : Nat} {u v c d e : Bool}

theorem placedBank (p : Dual Y o a t u v c d k m) (r : Reaches k u v c d e) (i : Bool) :
    EpochFork.Holds (frame (Y i) o a (instant t m)) EpochFork.Bank.width
      (EpochFork.Bank.word c d ((!e) ^^ i)) := by
  have z : EpochFork.Holds (frame (Y i) o a (epoch t (m+3))) 122 (EpochFork.state c d) := by
    cases i
    · exact (p.1 false).2.2.2.2.2.2
    have q := EpochFork.repeats (p.1 true).2.2.2.2.2.2 5
    rw [←later] at q
    rw [show epoch t (m+3)=t+onset m+44+156+12*5 by unfold epoch onset;omega]
    exact q
  obtain ⟨b,h⟩ := EpochFork.Bank.ready z
  have y := raw (calibrated p r i 0)
  rw [Nat.zero_add,Nat.mul_zero,Nat.add_zero,EpochFork.Bank.count] at y
  have g : b= ((!e) ^^ i) := (EpochFork.Bank.carry h).2.1.symm.trans y
  rw [instant,later,←g]
  exact h

theorem joint (q : EpochFork.Holds x EpochFork.Bank.width (EpochFork.Bank.word c d e)) :
    Joint (Carrier.ray x (gap+48)) c d e :=
  ⟨EpochFork.Bank.lap q 5733983,settle (checked c) q⟩

theorem every (q : EpochFork.Holds x EpochFork.Bank.width (EpochFork.Bank.word c d e))
    (n : Nat) :
    Joint (Carrier.ray x (gap+48+6*n)) c (EpochFork.Bank.count d e n).1
      (EpochFork.Bank.count d e n).2 := by
  rw [Nat.add_comm,Carrier.add]
  exact joint (EpochFork.Bank.states q n)

theorem location (q : Joint x c d e) :
    EpochFork.Registers.slot x 3=↑(address c) := by
  have h := EpochFork.seed (EpochFork.Bank.low q.1).restart
  have g := q.2.1.toRail.later 0
  exact (h.index (i:=3) g).symm

theorem jointTests (q : Joint x c d e) :
    let j := (↑(address c) : Int)
    Carrier.ray x 3 (j-2)=(!( (!c) && d && (!e))) ∧
    Carrier.ray x 4 (j-2)=((c == d) && (d == e)) ∧
    Carrier.ray x 9 (j-2)=(c || d || e) := by
  simp only [q.2.2]
  cases c <;> cases d <;> cases e <;> decide

end Fourth

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
