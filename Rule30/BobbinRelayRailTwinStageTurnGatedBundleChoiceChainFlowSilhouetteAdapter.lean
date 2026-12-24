import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowSilhouetteTracks

/-! Match every certified raw cell in the pulse interface for every admissible initial row. The interior after a terminating pulse is left unrestricted. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Silhouette

open Paths (Point tap)

variable {u : Program} {j k i n B : Nat} {f : Tape → Tape}

/-- Equality of both unary prefixes and the single sign at the low. -/
def Same (u : Program) (i j : Nat) (a b : Point → Bool) : Prop :=
  ∀r, let l := i+earned u j r
      let c := credit l (state u j r)
      (∀z≤l,a (firstPoint u r z)=b (firstPoint u r z)) ∧
      (∀z≤c,a (creditPoint u r z)=b (creditPoint u r z)) ∧
      a (signedPoint u r c)=b (signedPoint u r c)

theorem atFront (x : Row) (u : Program) (r z : Nat) :
    tap x (firstPoint u r z)=front x u r z := rfl

theorem atProbe (x : Row) (u : Program) (r z : Nat) :
    tap x (creditPoint u r z)=probe x u r z := by
  dsimp only [tap,creditPoint,probe]
  congr 1
  omega

theorem atSign (x : Row) (u : Program) (r z : Nat) :
    tap x (signedPoint u r z)=sign x u r z := by
  dsimp only [tap,signedPoint,sign]
  congr 1
  omega

theorem agrees (h : Lap u j k) (g : Supports f n B i j) :
    Same u i j (bit u j k i) (tap (row f n B j u)) := by
  intro r a c
  obtain ⟨p,q,m⟩ := screen g u r
  refine ⟨fun z l => ?_,fun z l => ?_,?_⟩
  · rw [atFront,p _ l]
    exact frontTrain h _ l
  · rw [atProbe,q _ l]
    exact backTrain h _ l
  rw [atSign]
  exact (signed h i r).trans m.symm

theorem observing (h : Lap u j k) (g : Supports f n B i j)
    (verdict : (Point → Bool) → Prop)
    (test : ∀a b,Same u i j a b → (verdict a ↔ verdict b)) :
    verdict (bit u j k i) ↔ verdict (tap (row f n B j u)) := test _ _ (agrees h g)

end Silhouette

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
