import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortFlashPulse

/-!
The loaded charge is one program period per input unit. Each contact advances one instruction phase per argument unit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Flash
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

variable {d i j t z : Nat}

def charge (d : Nat) := 54*d
def beta (d : Nat) := charge d+54
def units (d : Nat) := beta d+charge d
def frame (d i j : Nat) := beta d*j-charge d*i
def strike (d i j : Nat) := atGate (frame d i j) (charge d*i)

theorem account (a : i≤j) : frame d i j+charge d*i=beta d*j := by
  have c := Nat.mul_le_mul_left (charge d) a
  rw [frame,beta,Nat.add_mul]
  omega

theorem offset (a : i≤j) :
    frame d i j=54*(j+d*(j-i)) := by
  have c := account (d:=d) a
  rw [beta,charge,Nat.add_mul,Nat.mul_assoc,Nat.mul_assoc] at c
  rw [Nat.mul_add,Nat.mul_sub]
  have := Nat.mul_le_mul_left d a
  omega

theorem start (d i : Nat) : frame d i i=54*i := by rw [offset (Nat.le_refl _)];simp

theorem phase {M : Machine} (a : i≤j) (h : t<54) :
    Trigger.card M ((frame M.d i j+t)/54)=Trigger.card M j ∧ (frame M.d i j+t)%54=t := by
  rw [offset a,Nat.add_comm,Nat.add_mul_div_left _ _ (by decide),
    Nat.div_eq_of_lt h,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
  exact ⟨Trigger.sameCard (Nat.add_mul_mod_self_left ..),rfl⟩

theorem drift (p : 0<d) : 0<charge d ∧ 0<beta d ∧ 0<units d ∧ units d≤14*charge d := by
  unfold units beta charge;omega

end Escort.Flash

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
