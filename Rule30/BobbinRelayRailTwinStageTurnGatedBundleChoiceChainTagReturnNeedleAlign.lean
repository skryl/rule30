import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturnNeedleSplit

/-!
After measuring the rear at the word marker, a finite offset lands
on the runner. Its parameters are the phase of the active slot and
the bounded width. This offset is in the forward light cone.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tag

namespace Return
open Flow

namespace Needle
open Flow.Paths

variable {G D k a q s j : Nat}

def rays (D s : Nat) := s+2*D*(s/D)
def charge (G D s j : Nat) := G*s+G*rays D s+s/D+j
def gapRay (G D s : Nat) := G*root D-G*rays D s
def gapTick (G D s j : Nat) := G*root D-charge G D s j

def ride (G D s j : Nat) : Point :=
  (30840*gapRay G D s+15*gapTick G D s j-(15990*G+780+14850*j),
   45279*gapRay G D s-(23483*G+1120+21796*j))

theorem boundedRide (h : Split G D k a q s j) :
    G*rays D s≤G*root D ∧ charge G D s j≤G*root D ∧
      8*G≤gapRay G D s := by
  have u := high h
  have z := h.bounded
  have b := h.base
  have r : rays D s<2*(2*D) := by
    have v := Nat.mul_le_mul_left (2*D) u
    unfold rays;omega
  have l := Nat.mul_le_mul_left G (show rays D s+8≤root D by unfold root;omega)
  rw [Nat.mul_add,Nat.mul_comm G 8] at l
  have m := Nat.mul_le_mul_left G (show s+rays D s+2≤root D by unfold root;omega)
  rw [Nat.mul_add,Nat.mul_add] at m
  have t := h.lag
  have e := h.positive
  unfold charge gapRay
  omega

theorem rideOK (h : Split G D k a q s j) : localStep (ride G D s j) := by
  have v := (boundedRide h).2.2
  have t := h.lag
  have e := h.positive
  dsimp only [localStep,ride]
  omega

theorem splitPoint (h : Split G D k a q s j) :
    k+2*D*(k/D)=3*(2*D)*q+rays D s ∧
    G*k+G*(k+2*D*(k/D))+2*(a+1)=
      G*(3*(2*D)*q)+2*((G*D+1)*q)+charge G D s j := by
  have u : k+2*D*(k/D)=3*(2*D)*q+rays D s := by
    rw [h.head,h.groupAt,rays,Nat.mul_add (2*D),←Nat.mul_assoc (2*D) 2 q,
      Nat.mul_comm (2*D) 2,Nat.mul_assoc 2 (2*D) q,Nat.mul_assoc 3 (2*D) q]
    omega
  have z : G*(2*D*q)+2*q=2*((G*D+1)*q) := by
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc 2 D q,←Nat.mul_assoc G 2,Nat.mul_comm G 2,
      Nat.mul_assoc 2 G (D*q),←Nat.mul_assoc G D q]
    omega
  refine ⟨u,?_⟩
  rw [u,←h.operand,h.head,h.groupAt,Nat.mul_add G (2*D*q),
    Nat.mul_add G (3*(2*D)*q),charge]
  omega

theorem separate (G D k a j : Nat) :
    lag G D k a j=Flow.Paths.join (entry G (k+2*D*(k/D))
      (G*k+G*(k+2*D*(k/D))+2*(a+1))) (gap j) := by
  apply Prod.ext <;> dsimp only [lag,spot,marker,entry,slab,stamp,Flow.Paths.join] <;> omega

theorem startRunner (h : Split G D k a q s j) :
    Flow.Paths.join (lag G D k a j) (ride G D s j)=runner G D q 0 := by
  obtain ⟨r,t⟩ := splitPoint h
  rw [separate,t,r,runner,Nat.mul_zero,Nat.add_zero,Nat.mul_zero,Nat.add_zero]
  obtain ⟨u,v,l⟩ := boundedRide h
  have w := h.lag
  have e := h.positive
  have b : gapRay G D s+G*rays D s=G*root D := Nat.sub_add_cancel u
  have c : gapTick G D s j+charge G D s j=G*root D := Nat.sub_add_cancel v
  apply Prod.ext <;> dsimp only [entry,stamp,slab,Flow.Paths.join,ride,gap] <;>
    simp only [Nat.mul_zero,Nat.add_zero,Nat.mul_add G (3*(2*D)*q)] <;> omega

end Needle

end Return

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
