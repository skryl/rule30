import Rule30.BobbinRelayRailTwinStageTurnGatedParityWaveWakePortMixChainReturnTargetFusionToggle

/-!
Two fixed-background startups put opposite fourth bits at one common absolute date, keeping the three calibrated inputs and every initial cell on the data side unchanged.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
open RingScan Carry Shadow.Control Counter Growth Bundle
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Long
open Fourth
variable {x y : Row} {o a : Int} {t m k z : Nat} {u v c d e : Bool} {g h f : Op}

def stop (t m : Nat) := t+onset (m+6)+44

def source (x : Row) (o a : Int) (t : Nat) (f : Op) (b : Bool) (k m : Nat) (i : Bool) :=
  place (precharge x o a t f b k (if i then m else m+6)) o a (stop t m)

def Choices (Y : Bool → Row) (o a : Int) (t m : Nat) (c d e : Bool) :=
  let s := Fourth.mark t (m+6)
  let X := fun i => frame (Y i) o a s
  (∀i,Exterior (Y i) (stop t m) ∧ Fourth.Joint (X i) c d e) ∧
  (∀j,intercept o a t≤j → Y true j=Y false j) ∧
  X true (↑(Fourth.address c))=(!X false (↑(Fourth.address c)))

theorem choose (p : block x o a t=home u) (q : Fixed x t)
    (f : Op) (b : Bool) (A : Routes k 44 g h) (l : bound≤m)
    (B : Reaches k u (f u b) (g u (f u b)) (h u (f u b)) e) :
    Choices (source x o a t f b k m) (o-biasAt o a (stop t m)) a t m
      (g u (f u b)) (h u (f u b)) (!e) := by
  have L : 6153≤m := Nat.le_trans (by unfold bound;omega) l
  have e0 := primed (g:=g) (h:=h) (k:=k) p f b A L
  have e1 := primed (g:=g) (h:=h) (k:=k) (m:=m+6) p f b A (by omega)
  have G := matched checked p f b k l
  have H := Fourth.toggle e0 B G
  have J : wall (precharge x o a t f b k m) o a (stop t m) := by
    rw [show stop t m=t+onset m+44+3*40 by unfold stop onset;omega]
    exact sustained e0.2.2.2.2.1 40
  have i := (ignite x o a t f b k m).1
  have j := (ignite x o a t f b k (m+6)).1
  simp only [Choices,source,fixedFrame,Bool.false_eq_true,if_false,if_true]
  refine ⟨?_,?_,H⟩
  · intro a'
    cases a' <;> simp only [Bool.false_eq_true,if_false,if_true]
    · exact ⟨exterior e1.2.2.2.2.1 (east q j),(Fourth.both e1 B).1⟩
    exact ⟨exterior J (east q i),(Fourth.both e0 B).2⟩
  intro n l
  let w := n+biasAt o a (stop t m)
  have V : intercept o a t≤w := by unfold w;unfold intercept at *;omega
  exact (i w V).trans (j w V).symm

end Long

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Parity.Recovery.Bank.Wave.Wake.Port.Mix.Chain.Return.Target.Binary.Countdown.Fusion
