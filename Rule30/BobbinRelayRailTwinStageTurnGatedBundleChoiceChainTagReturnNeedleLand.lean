import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTagReturnNeedleAlign

/-!
The second coincidence leaves only a bounded displacement. Its
components depend on the phase, the measured rear width and the
fixed program. They do not depend on the tape or the turn count.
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

def finalRay (D s j : Nat) := 2*D*(s+power D s j+2)
def finalTick (G D s j b : Nat) :=
  G*(s+2*D*(s+1)+(2*D-b))+(G*D-1)*power D s j+s/D

def pad (G D s j b : Nat) : Point := stamp G (finalRay D s j) (finalTick G D s j b)
def target (G D k a b : Nat) : Point := (wake G D k a b,westward G D k a)

theorem padOK (G D s j b : Nat) : localStep (pad G D s j b) := localStamp ..

theorem finalSlots (h : Split G D k a q s j) :
    turns D k a=pitch D*q+root D+finalRay D s j := by
  have b : 2*D*q+s+(q+power D s j)+6=(2*D+1)*q+4+(s+power D s j+2) := by
    rw [Nat.succ_mul (2*D) q];omega
  rw [turns,h.groupAt,h.appends,b,periodPitch h.base,root,finalRay,
    Nat.mul_add (2*D) ((2*D+1)*q+4),Nat.mul_add (2*D) ((2*D+1)*q),
    ←Nat.mul_assoc (2*D) (2*D+1),Nat.mul_comm (2*D) 4]

theorem finalPulses (h : Split G D k a q s j) (b : Nat) :
    pause G D k a b=G*(pitch D*q+root D)+(G*D+1)*q+finalTick G D s j b := by
  have u : k+2*D*(k+5)+(2*D-b)=pitch D*q+root D+(s+2*D*(s+1)+(2*D-b)) := by
    rw [h.groupAt,periodPitch h.base,root,Nat.mul_assoc (2*D) (2*D+1) q,Nat.succ_mul (2*D) q,
      show 2*D*q+s+5=2*D*q+4+(s+1) by omega,
      Nat.mul_add (2*D) (2*D*q+4) (s+1),Nat.mul_add (2*D) (2*D*q) 4,
      Nat.mul_add (2*D) (2*D*q) q,Nat.mul_comm (2*D) 4]
    omega
  have d := h.base
  have e := Nat.mul_pos h.positive (show 0<D by omega)
  have v : (G*D-1)*q+2*q=(G*D+1)*q := by
    rw [←Nat.add_mul,show G*D-1+2=G*D+1 by omega]
  rw [pause,u,Nat.mul_add G (pitch D*q+root D),h.appends,Nat.mul_add (G*D-1),
    h.head,finalTick]
  omega

theorem lands (h : Split G D k a q s j) (b : Nat) :
    Flow.Paths.join (master G D q) (pad G D s j b)=target G D k a b := by
  rw [master,pad,sum,←finalSlots h,←finalPulses h];rfl

def travel (p : Point) (G D n : Nat) :=
  Flow.Paths.join p (stamp G (bridge D*n) (bridgePulse G D*n))

theorem stride (p : Point) (G D n : Nat) :
    travel p G D (n+1)=Flow.Paths.join (travel p G D n)
      (stamp G (bridge D) (bridgePulse G D)) := by
  have t : stamp G (bridge D*(n+1)) (bridgePulse G D*(n+1))=
      Flow.Paths.join (stamp G (bridge D*n) (bridgePulse G D*n))
        (stamp G (bridge D) (bridgePulse G D)) := by rw [sum,Nat.mul_succ,Nat.mul_succ]
  rw [travel,t,travel]
  simp only [Flow.Paths.join,Nat.add_assoc]

def start (G D k a j s : Nat) := Flow.Paths.join (lag G D k a j) (ride G D s j)

theorem destination (u : Split G D k a q s j) (n m : Nat) :
    travel (start G D k a j s) G D n=master G D m ↔ m=q ∧ n=q := by
  have z : travel (start G D k a j s) G D n=runner G D q n := by
    rw [travel,start,startRunner u,runner,sum,runner,Nat.mul_zero,Nat.add_zero,Nat.mul_zero,Nat.add_zero]
  rw [z,meeting u.positive u.base]

end Needle

end Return

end Tag

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
