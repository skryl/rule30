import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionRepeat

/-!
The four startup timings control both high digits independently at a common date on the same physical addresses.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Long
open Fourth
variable {x y : Row} {o a : Int} {t m k z : Nat} {u v c d e : Bool} {g h f : Op}

def four (x : Row) (o a : Int) (t : Nat) (f : Op) (b : Bool) (k m : Nat) (i j : Bool) :=
  let h := if i then m else m+3
  place (precharge x o a t f b k (if j then h else h+6)) o a (stop t (m+3))

theorem earlier (p : block x o a t=home u) (q : Fixed x t)
    (f : Op) (b : Bool) (A : Routes k 44 g h) (l : bound≤m)
    (B : Reaches k u (f u b) (g u (f u b)) (h u (f u b)) e) :
    Choices (four x o a t f b k m true) (o-biasAt o a (stop t (m+3))) a t (m+3)
      (g u (f u b)) (h u (f u b)) e := by
  have L : 6153≤m := Nat.le_trans (by unfold bound;omega) l
  have e0 := primed (g:=g) (h:=h) (k:=k) p f b A L
  have e1 := primed (g:=g) (h:=h) (k:=k) (m:=m+6) p f b A (by omega)
  have G := matched checked p f b k l
  have H := Fourth.toggle e0 B G
  have V0 := Fourth.preserve (Fourth.both e0 B).2 (Fourth.both e1 B).1 H 60
  rw [←later,←later,show Fourth.mark t (m+6)+60=Fourth.mark t (m+3+6)
    by unfold Fourth.mark epoch onset;omega] at V0
  have J' : wall (precharge x o a t f b k (m+6)) o a (stop t (m+3)) := by
    rw [show stop t (m+3)=t+onset (m+6)+44+3*20 by unfold stop onset;omega]
    exact sustained e1.2.2.2.2.1 20
  have J : wall (precharge x o a t f b k m) o a (stop t (m+3)) := by
    rw [show stop t (m+3)=t+onset m+44+3*60 by unfold stop onset;omega]
    exact sustained e0.2.2.2.2.1 60
  have i := (ignite x o a t f b k m).1
  have j := (ignite x o a t f b k (m+6)).1
  simp only [Choices,four,fixedFrame,Bool.false_eq_true,if_false,if_true]
  refine ⟨?_,?_,V0⟩
  · intro a'
    cases a' <;> simp only [Bool.false_eq_true,if_false,if_true]
    · exact ⟨exterior J' (east q j),(Fourth.ten e1 B).1⟩
    exact ⟨exterior J (east q i),(Fourth.ten e0 B).2⟩
  intro n l
  let w := n+biasAt o a (stop t (m+3))
  have V : intercept o a t≤w := by unfold w;unfold intercept at *;omega
  exact (i w V).trans (j w V).symm

theorem quartet (p : block x o a t=home u) (q : Fixed x t)
    (f : Op) (b : Bool) (A : Routes k 44 g h) (l : bound≤m)
    (B : Reaches k u (f u b) (g u (f u b)) (h u (f u b)) e) :
    ∀i,Choices (four x o a t f b k m i) (o-biasAt o a (stop t (m+3))) a t (m+3)
      (g u (f u b)) (h u (f u b)) ((!e) ^^ i) := by
  intro i
  cases i
  · rw [Bool.xor_false]
    exact choose (g:=g) (h:=h) (k:=k) (m:=m+3) p q f b A (by omega) B
  rw [Bool.xor_true,Bool.not_not]
  exact earlier p q f b A l B

end Long

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
