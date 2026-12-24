import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortGuardRunRates

/-!
The one active command and the colliding status agree with the finite compiler without reading any unbounded number from a measurement.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.GuardRun
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

variable {M : Machine} {x : Row} {i j r a b : Nat}

def Live (x : Row) (M : Machine) (i : Nat) :=
  Launch.horizon (Trigger.width M.d)≤i ∧
    ∃y,Trigger.Active y (Trigger.width M.d) (cards M i) (units M.d*i) ∧ x=Trigger.home y

theorem delayed (h : Trigger.Supports M) (f : Live x M i) (l : 15*j+2≤Trigger.width M.d) :
    Rule30.run x (326940*j) 408=(15*j==Trigger.card M i) := by
  obtain ⟨t,y,z,rfl⟩ := f
  have u := Nat.le_mul_of_pos_left i (amount M.d).1
  have e := Trigger.fixedPin (j:=j) (capacity h i) z l (by unfold Launch.horizon at t;omega)
  simpa [cards] using e

theorem armed (h : Trigger.Supports M) (f : Live x M i) (v : r<M.d)
    (y : a<Trigger.radix M.d) (z : b<Trigger.radix M.d) :
    Trigger.fires x M.d r a b ↔ ¬M.done i ∧ r=i%M.d ∧
      a=(Charged.line M i).a ∧ b=(Charged.line M i).b := by
  have g := Trigger.small v y z
  rw [Trigger.fires,delayed (j:=Trigger.rank M.d r a b) h f g,beq_iff_eq]
  change Trigger.address M.d r a b=Trigger.card M i ↔ _
  by_cases l : M.done i
  · rw [(Trigger.zero M _).mpr l]
    simp [Trigger.address,Trigger.rank,l] <;> omega
  rw [Trigger.stated l,Trigger.separate v (Nat.mod_lt _ M.pos) y (h _).1,and_iff_right l]

theorem stop (h : Trigger.Supports M) (f : Live x M i) :
    x 408=true ↔ M.done i := by
  have e := delayed (j:=0) h f (Trigger.wide M.d)
  simp only [Nat.mul_zero,Rule30.run] at e
  rw [e,beq_iff_eq,eq_comm,Trigger.zero]

theorem settled (h : Clear M.d i j) (l : (M.d+1)*i≤M.d*j) :
    Flow.after (cards M i) (reach M.d i j+1) 0=status M j := by
  obtain ⟨m,g⟩ := Nat.exists_eq_add_of_le l
  have e := account h
  have u (x : Nat) : beta M.d*x=2*M.d*(M.d*x)+2*x := by
    rw [beta,Nat.add_mul,Nat.mul_assoc (2*M.d)]
  rw [units,Nat.add_mul,u,u,g,Nat.mul_add,Nat.add_mul (M.d) 1 i,Nat.one_mul,
    Nat.mul_add (2*M.d) (M.d*i)] at e
  apply odd (m:=m)
  omega

end Escort.GuardRun

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
