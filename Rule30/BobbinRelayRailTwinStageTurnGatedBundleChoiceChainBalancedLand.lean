import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedCarrier

/-!
Recover one whole-period origin by a local shift and a fourth
contact. Its time depends on the actual release.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Balanced
open Two.Residue (Machine)

open Flow.Paths (Point localStep)

variable {G d a k n t m : Nat}

def reach (d : Nat) := sweep d-pitch d
def swing (G d a : Nat) := scale G*reach d+a
def follower (G d a k n t : Nat) :=
  Flow.Paths.join (Flow.Paths.join (rack G d a k n) (trim G d)) (beat G (reach d*t) (swing G d a*t))

theorem vanish (G d z : Nat) (u : Point) :
    Flow.Paths.join u (beat G (d*0) (z*0))=u := by
  simp only [beat,Tag.Return.Needle.stamp,Flow.Paths.join,Nat.mul_zero,Nat.add_zero]

theorem go (G d a k n t : Nat) :
    follower G d a k n 0=Flow.Paths.join (rack G d a k n) (trim G d) ∧
    follower G d a k n (t+1)=Flow.Paths.join (follower G d a k n t)
      (beat G (reach d) (swing G d a)) := by
  unfold follower
  exact ⟨vanish ..,stepsFrom ..⟩

theorem associating (p q r : Point) :
    Flow.Paths.join (Flow.Paths.join p q) r=Flow.Paths.join p (Flow.Paths.join q r) := by
  simp only [Flow.Paths.join,Nat.add_assoc]

theorem transfer (p : 0<d) (l : d≤G) (a k n t : Nat) :
    follower G d a k n t =
      beat G (pitch d*k+d*n+d+reach d*t)
        (slope G d a*k+fare G d*n+scale G*d+swing G d a*t) := by
  rw [follower,rack,prize,Nat.mul_zero,Nat.add_zero,Charged.Dual.shift _ (delta G d),
    associating _ (delta G d),removes p l,dock,sum,sum,sum]

theorem equations (g : 0<G) (p : 0<d) (l : a≤G) :
    (pitch d*k+d*n+d+reach d*t=travel d k m ∧
      slope G d a*k+fare G d*n+scale G*d+swing G d a*t=spent G d k m) ↔
      n=m ∧ k=t := by
  have c := straight g l d k
  have b := debited g p n
  have u := solvent g p k m
  have v : swing G d a*t=scale G*(reach d*t)+a*t := by
    rw [swing,Nat.add_mul,Nat.mul_assoc]
  have z : travel d k m=pitch d*k+reach d*k+d+d*m := by
    rw [travel,←Nat.add_mul,reach,Nat.add_sub_of_le (Nat.le_of_lt (wide p).2.2)]
  have r : 0<reach d := Nat.sub_pos_of_lt (wide p).2.2
  constructor
  · rintro ⟨j,e⟩
    have h := congrArg (scale G*·) j
    dsimp only at h
    rw [Nat.mul_add,Nat.mul_add,Nat.mul_add] at h
    rcases Nat.lt_trichotomy k t with y|y|y
    · have f := Nat.mul_lt_mul_of_pos_left y r
      have w := Nat.mul_le_mul_left a (Nat.le_of_lt y)
      have := Nat.mul_le_mul_left d (show m≤n by omega)
      omega
    · subst t
      exact ⟨by omega,rfl⟩
    have f := Nat.mul_lt_mul_of_pos_left y r
    have w := Nat.mul_le_mul_left a (Nat.le_of_lt y)
    have := Nat.mul_le_mul_left d (show n≤m by omega)
    omega
  rintro ⟨rfl,rfl⟩
  rw [z,Nat.mul_add,Nat.mul_add,Nat.mul_add] at u
  omega

theorem landed (g : 0<G) (p : 0<d) (l : d≤G) (u : a≤G) :
    follower G d a k n t=main G d k m ↔ n=m ∧ k=t := by
  rw [transfer p l,arrival,same g,equations g p u]

end Balanced

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
