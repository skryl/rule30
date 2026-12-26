import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionSplit

/-!
Both versions of the chosen fourth bit remain complementary through every intervening physical tick. The repeated carry signals and all three control digits agree.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Fourth
variable {x y : Row} {o a : Int} {t m k z : Nat} {u v c d e : Bool}

theorem preserve (p : Joint x c d e) (q : Joint y c d e)
    (r : x (↑(address c))=(!y (↑(address c)))) (n : Nat) :
    Carrier.ray x n (↑(address c))=(!Carrier.ray y n (↑(address c))) := by
  rw [trace p,trace q,r]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [carry,carry,ih]
    cases carry c d e (y (↑(address c))) n <;> cases drive c d e n <;> rfl

theorem visits (p : Installed x o a t u v c d k m) (r : Reaches k u v c d e)
    (n : Nat) :
    Joint (frame x o a (mark t m+6*n)) c
      (EpochFork.Bank.count d (!e) n).1 (EpochFork.Bank.count d (!e) n).2 := by
  have h := every (entry p r) n
  rw [mark,settleAt,Nat.add_assoc (epoch t m),Nat.add_assoc EpochFork.Bank.delay,
    later x o a (epoch t m),Carrier.add _ EpochFork.Bank.delay]
  exact h

theorem ten (p : Installed x o a t u v c d k m) (r : Reaches k u v c d e) :
    Joint (frame x o a (mark t (m+3))) c d e ∧
    Joint (frame x o a (mark t (m+6+3))) c d e := by
  have f := visits p r 10
  have g := visits p r 30
  rw [show EpochFork.Bank.count d (!e) 10=(d,e) by cases d <;> cases e <;> rfl,
    show mark t m+6*10=mark t (m+3) by unfold mark epoch onset;omega] at f
  rw [show EpochFork.Bank.count d (!e) 30=(d,e) by cases d <;> cases e <;> rfl,
    show mark t m+6*30=mark t (m+6+3) by unfold mark epoch onset;omega] at g
  exact ⟨f,g⟩

end Fourth

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
