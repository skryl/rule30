import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturnNeedle

/-!
Two further probes meet at the period index of the selected slot.
Neither a numerical period counter nor a queue reader is needed to
recognize contact. The two strides depend on program geometry alone.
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

variable {G D m n q : Nat}

def bridge (D : Nat) := (2*D)*(2*D-2)
def pitch (D : Nat) := 3*(2*D)+bridge D
def root (D : Nat) := 4*(2*D)
def pitchPulse (G D : Nat) := G*pitch D+(G*D+1)
def bridgePulse (G D : Nat) := G*bridge D-(G*D+1)

def master (G D m : Nat) := stamp G (pitch D*m+root D)
  (G*(pitch D*m+root D)+(G*D+1)*m)
def runner (G D q n : Nat) := stamp G (3*(2*D)*q+root D+bridge D*n)
  (G*(3*(2*D)*q+root D)+2*((G*D+1)*q)+bridgePulse G D*n)

theorem beginning (G D : Nat) :
    master G D 0=stamp G (root D) (G*root D) := by simp [master]

theorem masterStride (G D m : Nat) :
    master G D (m+1)=Flow.Paths.join (master G D m) (stamp G (pitch D) (pitchPulse G D)) := by
  rw [master,master,sum,pitchPulse,Nat.mul_succ,Nat.mul_succ,
    show pitch D*m+pitch D+root D=pitch D*m+root D+pitch D by omega,
    Nat.mul_add G (pitch D*m+_)]
  congr 1;omega

theorem runnerStride (G D q n : Nat) :
    runner G D q (n+1)=Flow.Paths.join (runner G D q n) (stamp G (bridge D) (bridgePulse G D)) := by
  rw [runner,runner,sum,Nat.mul_succ,Nat.mul_succ]
  simp only [Nat.add_assoc]

theorem periodPitch (d : 2≤D) : pitch D=(2*D)*(2*D+1) := by
  have v : (2*D)*(2*D-2+3)=(2*D)*(2*D+1) := by rw [show 2*D-2+3=2*D+1 by omega]
  rw [Nat.mul_add,Nat.mul_comm (2*D) 3] at v
  unfold pitch bridge
  omega

theorem enough (h : 0<G) (d : 2≤D) : G*D+1≤G*bridge D := by
  have a : 2*D≤bridge D := Nat.le_mul_of_pos_right _ (by omega)
  have z := Nat.mul_le_mul_left G a
  rw [←Nat.mul_assoc G 2 D,Nat.mul_comm G 2,Nat.mul_assoc 2 G D] at z
  have e := Nat.mul_pos h (show 0<D by omega)
  omega

theorem meeting (h : 0<G) (d : 2≤D) :
    runner G D q n=master G D m ↔ m=q ∧ n=q := by
  have u : bridgePulse G D*n+(G*D+1)*n=G*(bridge D*n) := by
    rw [bridgePulse,←Nat.add_mul,Nat.sub_add_cancel (enough h d),Nat.mul_assoc]
  rw [runner,master,same h]
  constructor
  · rintro ⟨x,y⟩
    rw [←x,Nat.mul_add G (3*(2*D)*q+root D)] at y
    have e : (G*D+1)*(m+n)=(G*D+1)*(2*q) := by
      rw [Nat.mul_add,←Nat.mul_assoc (G*D+1) 2 q,Nat.mul_comm (G*D+1) 2,
        Nat.mul_assoc 2 (G*D+1)]
      omega
    have v := Nat.eq_of_mul_eq_mul_left (show 0<G*D+1 by omega) e
    rw [pitch,Nat.add_mul] at x
    rcases Nat.lt_trichotomy m q with z|z|z
    · have a := Nat.mul_lt_mul_of_pos_left z (show 0<3*(2*D) by omega)
      have b := Nat.mul_le_mul_left (bridge D) (show m≤n by omega)
      omega
    · omega
    have a := Nat.mul_lt_mul_of_pos_left z (show 0<3*(2*D) by omega)
    have b := Nat.mul_le_mul_left (bridge D) (show n≤m by omega)
    omega
  rintro ⟨e,v⟩
  subst m;subst n
  rw [pitch,Nat.add_mul,show 3*(2*D)*q+bridge D*q+root D=
    3*(2*D)*q+root D+bridge D*q by omega,Nat.mul_add G (3*(2*D)*q+root D)]
  exact ⟨rfl,by omega⟩

end Needle

end Return

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
