import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionQuartet
import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionPulse

/-!
A generated NOR drives the long path while the two extra startup bits choose its sign and reverse the fourth register. Neither code nor arithmetic data depend on the launch time.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Long
variable {x : Row} {o a : Int} {t m : Nat} {u : Bool}

theorem gate (p : block x o a t=home u) (q : Fixed x t)
    (f : Op) (b : Bool) (l : bound≤m) :
    let z := isZero u (f u b)
    let X := four x o a t f b Direct.code m
    let v := o-biasAt o a (stop t (m+3))
    let Y := fun i j => frame (X i j) v a (Fourth.mark t (m+3+6))
    ∀i, Choices (X i) v a t (m+3) true z (!i) ∧
      (∀j, Fourth.Link (Y i j) ((!i) ^^ z)) ∧
      (∀s, Carrier.ray (Y i true) s 5733981=(!Carrier.ray (Y i false) s 5733981)) ∧
      (∀j k, intercept v a t≤k → X i j k=x (k+biasAt o a (stop t (m+3)))) := by
  intro z X v Y i
  have r : Choices (X i) v a t (m+3) true z (!i) := by
    have h := quartet (k:=Direct.code) (g:=fun _ _ => true) (h:=isZero)
      p q f b Direct.routes l (Direct.aligned u (f u b)) i
    rw [Bool.not_false,Bool.true_xor] at h
    exact h
  refine ⟨r,fun j => Fourth.link (r.1 j).2,
    Fourth.preserve (r.1 true).2 (r.1 false).2 r.2.2,?_⟩
  intro j k e
  let n := if i then m else m+3
  have E : intercept o a t≤k+biasAt o a (stop t (m+3)) := by
    unfold v at e
    unfold intercept at *
    omega
  exact (ignite x o a t f b Direct.code (if j then n else n+6)).1 _ E

end Long

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
