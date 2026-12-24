import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainFlowEdgePlain

/-! Interpolate between the two sampled phases. The extra distance is nondecreasing and changes by at most the elapsed clock, even across a period boundary. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
open RingScan Carry Shadow.Control Counter Growth Orbit Divide
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace Relay
open Paths Two.Residue

namespace Edge

def A (d : Nat) := 340*P d-15
def B (d : Nat) := P d * W d-T d-A d
def rise (d : Nat) (r : Int) :=
  min r (A d) + min (max 0 (r-bump d)) (B d)
def ramp (d : Nat) (r : Int) := r+rise d r

theorem pPos (d : Nat) : 0<P d := by unfold P;omega

theorem lengths (d : Nat) :
    0≤A d ∧ A d≤bump d ∧ 0≤B d ∧ bump d+B d≤T d := by
  have l : K d+340≤W d := by unfold K W cost Paths.width;omega
  have g : W d+440≤2*K d := by unfold K W cost Paths.width;omega
  have e := pPos d
  have r := Int.mul_le_mul_of_nonneg_right l (Int.le_of_lt e)
  have s := Int.mul_le_mul_of_nonneg_right g (Int.le_of_lt e)
  rw [Int.add_mul] at r
  rw [Int.add_mul,Int.mul_assoc] at s
  unfold B A bump T
  rw [Int.mul_comm (P d) (W d)]
  omega

theorem slope (d : Nat) {u v : Int} (h : u≤v) :
    v-u≤ramp d v-ramp d u ∧ ramp d v-ramp d u≤2*(v-u) := by
  have z := lengths d
  dsimp only [ramp,rise]
  omega

theorem corners (d : Nat) :
    ramp d 0=0 ∧ ramp d (bump d)=1120*P d ∧ ramp d (T d)=P d*W d := by
  obtain ⟨w,l,r,s⟩ := lengths d
  have b := speed d
  have h : bump d+A d=1120*P d := by unfold bump A;omega
  have g : T d+A d+B d=P d*W d := by unfold B;omega
  dsimp only [ramp,rise]
  omega

theorem interior (d : Nat) {u : Int} (l : 0≤u) (r : u<T d) :
    0≤ramp d u ∧ ramp d u<P d*W d ∧
    (ramp d u<1120*P d ↔ u<bump d) := by
  have a := corners d
  have h := slope d l
  have g := slope d (Int.le_of_lt r)
  rcases Int.le_total u (bump d) with z|z
  · have v := slope d z
    by_cases e : u=bump d
    · subst u;omega
    omega
  have v := slope d z
  omega

end Edge

end Relay

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice.Chain.Flow
