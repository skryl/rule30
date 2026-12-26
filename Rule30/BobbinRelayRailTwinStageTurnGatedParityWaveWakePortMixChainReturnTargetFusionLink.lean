import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionJoint
import Rule30.BobbinLogicTailPrimeEpochSwitchStripCompareOrderBridgeBankRail

/-!
The generated third-bit update controls the fourth-bit update along the fastest eastward path. The intervening XOR mask is always one.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Fourth

def flight := 2863897

def Link (x : Row) (r : Bool) :=
  let s := 1+flight
  let a := Carrier.ray x s 5733981
  Carrier.ray x 1 6185=r ∧ Carrier.ray x s 5733979=(!r) ∧ Carrier.ray x s 5733980=false ∧
    Act (Carrier.ray x (s+1)) 5733981 (a ^^ !r) ∧
    Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Rail.mask (Carrier.ray x 1) 6185 flight=true ∧
    Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Rail.through x 6185 5733981 1 flight a true

variable {x : Row} {d e : Bool}

theorem receiver (q : Joint x true d e) :
    Carrier.ray x (1+flight) 5733979=(!(e ^^ d)) := by
  have g := q.2.2 (1+flight)
  have h : drive true d e (1+flight)=(!(e ^^ d)) := by
    cases d <;> cases e <;> decide
  exact g.trans h

theorem link (q : Joint x true d e) : Link x (e ^^ d) := by
  let s := 1+flight
  let old := Carrier.ray x s 5733981
  have a : Carrier.ray x 1 6185=(e ^^ d) := by
    have w := (EpochFork.Bank.carry q.1).2.2.2.2
    rw [Bool.true_and] at w
    exact w
  have b := receiver q
  have g : Carrier.ray x s 5733980=false := q.2.1.guard s
  have h : Carrier.ray x (s+1) 5733981=(old ^^ !(e ^^ d)) := by
    have u : Carrier.ray x (s+1) 5733981=(old ^^ Carrier.ray x s 5733979) := q.2.1.write s
    rw [u,b]
  have y := Rule30.WriteChain.Strip.Head.Train.Compare.Order.Bridge.Bank.Rail.transfer (i:=6185) (j:=5733981) (x:=x)
    (u:=1) (d:=flight) (r:=old) (q:=e ^^ d) (sign:=true) (by decide) a g rfl
    (by rw [Bool.xor_true];exact b)
  have z : Rule30.Transit.Wake.Armed (Carrier.ray x (s+1)) 24 5733981 :=
    q.2.1.later (s+1)
  exact ⟨a,b,g,action z h,y⟩

theorem signal (q : EpochFork.Holds x EpochFork.Bank.width (EpochFork.Bank.word true d e))
    (n : Nat) :
    Link (Carrier.ray x (gap+48+6*n)) ((EpochFork.Bank.count d e n).2 ^^
      (EpochFork.Bank.count d e n).1) :=
  link (every q n)

end Fourth

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
