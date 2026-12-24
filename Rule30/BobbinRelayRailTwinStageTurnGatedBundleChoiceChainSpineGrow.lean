import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineGait

/-!
A positive affine correction and a large enough multiplier put every
new origin further along the same global line.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Spine
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)

variable {M : Machine} {G d a z w i : Nat}

def offset (d z w : Nat) := invoice d w+1-z
def gain (M : Machine) (i : Nat) := offset M.d (Balanced.weight M i) (payment M i)
def travel (M : Machine) (i : Nat) := M.d*(M.next i-i)

def Growing (M : Machine) :=
  ∀i,¬M.done i → M.d+2≤(Charged.line M i).a ∧ 0<gain M i

theorem positive (g : Growing M) (l : ¬M.done i) : 0<payment M i := by
  have h := (g i l).2
  unfold gain offset Balanced.weight at h
  by_cases e : payment M i=0
  · rw [e,invoice,if_pos rfl] at h
    omega
  omega

theorem rising (g : Growing M) (l : ¬M.done i) :
    i<M.next i ∧ M.d*M.next i=M.d*i+gain M i+i+span M.d (Charged.line M i).a*i := by
  obtain ⟨a,y⟩ := g i l
  have e : gain M i+Balanced.weight M i=invoice M.d (payment M i)+1 := by
    unfold gain offset at *
    omega
  have r := Junction.cost M i
  have b : (Charged.line M i).a=M.d+1+span M.d (Charged.line M i).a := by
    unfold span;omega
  have w := congrArg (·*i) b
  dsimp only at w
  rw [Nat.add_mul,Nat.succ_mul] at w
  constructor
  · apply Nat.lt_of_not_ge
    intro v
    have := Nat.mul_le_mul_left M.d v
    omega
  omega

theorem journey (g : Growing M) (l : ¬M.done i) :
    0<travel M i ∧ travel M i=i+gain M i+span M.d (Charged.line M i).a*i := by
  have h := (rising g l).2
  have y := (g i l).2
  rw [travel,Nat.mul_sub]
  omega

theorem arrives (h : Room M G) (g : Growing M) (l : ¬M.done i) (v : 2≤G) :
    chase G M.d (Charged.line M i).a (gain M i) i i=beam G (travel M i) := by
  rw [(journey g l).2]
  have t := (crossing (c:=gain M i) (i:=i) v (g i l).1 (Balanced.stride h i) (zero G)).mpr rfl
  rw [shift (zero G),formulaAt,onLine (by omega)] at t
  rw [formulaAt,t]
  rfl

theorem release (g : Growing M) (l : ¬M.done i) (v : 2≤G) :
    (scale G-1)*travel M i+M.d*M.next i=M.d*i+scale G*travel M i := by
  have h := Nat.mul_le_mul_left M.d (Nat.le_of_lt (rising g l).1)
  have e : 0<scale G := by unfold scale;omega
  rw [Nat.sub_mul,Nat.one_mul]
  have := Nat.le_mul_of_pos_left (travel M i) e
  have y : travel M i=M.d*M.next i-M.d*i := by rw [travel,Nat.mul_sub]
  omega

end Spine

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
