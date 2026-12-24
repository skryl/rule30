import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainJointRaw

/-!
Starting at any stage, charge the probe to the current front level.
The release cell is high only at the exact stage where the rear
clears. No later refill or overshoot can imitate that event.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Joint

variable {u : Flow.Program} {n B i j r s z : Nat} {f : Tape → Tape}

def endAt (u : Flow.Program) (j s : Nat) := s+Flow.state u j s

theorem increasing (u : Flow.Program) (j : Nat) (h : s≤r) :
    Flow.earned u j s≤Flow.earned u j r := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [←Nat.add_assoc,Flow.earned,credit];omega

theorem holds (h : z≤Flow.state u j s) :
    Flow.earned u j (s+z)=Flow.earned u j s := by
  induction z with
  | zero => rfl
  | succ z ih =>
    have e : Flow.state u j (s+z)≠0 := by rw [Flow.untilZero _ _ _ _ (by omega)];omega
    rw [←Nat.add_assoc,Flow.earned,ih (by omega),credit,beq_eq_false_iff_ne.mpr e]
    rfl

theorem clear (u : Flow.Program) (j s : Nat) :
    Flow.state u j (endAt u j s)=0 ∧ Flow.earned u j (endAt u j s)=Flow.earned u j s := by
  rw [endAt,Flow.untilZero _ _ _ _ (Nat.le_refl _)]
  exact ⟨Nat.sub_self _,holds (Nat.le_refl _)⟩

theorem reload (u : Flow.Program) (j s : Nat) :
    Flow.state u j (endAt u j s+1)=u (endAt u j s) ∧
    Flow.earned u j (endAt u j s+1)=Flow.earned u j s+1 := by
  rw [Flow.state,Flow.earned,(clear u j s).1,(clear u j s).2]
  simp [Divide.reload,credit]

theorem positions (u : Flow.Program) (j : Nat) (h : s≤r) :
    (Flow.state u j r=0 ∧ Flow.earned u j s=Flow.earned u j r ↔ r=endAt u j s) ∧
    (Flow.state u j r≠0 ∧ Flow.earned u j s=Flow.earned u j r ↔ r<endAt u j s) := by
  by_cases e : r≤endAt u j s
  · obtain ⟨z,rfl⟩ := Nat.exists_eq_add_of_le h
    have l : z≤Flow.state u j s := Nat.le_of_add_le_add_left e
    rw [holds l,Flow.untilZero _ _ _ _ l,endAt]
    omega
  have t := increasing u j (show endAt u j s+1≤r by omega)
  rw [(reload u j s).2] at t
  omega

/-- Both tests hold even after the crossing. No upper deadline and
no observation of the earlier stages are required. -/
theorem allStages (p : Supports f n B i j) (u : Flow.Program) (h : s≤r) :
    let y := Flow.row f n B j u
    let k := i+Flow.earned u j s
    flash y u r k=(r==endAt u j s) ∧ busy y u r k=decide (r<endAt u j s) := by
  have a := physical p u r (Nat.add_le_add_left (increasing u j h) i)
  dsimp only
  rw [a.1,a.2]
  constructor <;> apply Bool.eq_iff_iff.mpr <;>
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,decide_eq_true_eq,Nat.add_left_cancel_iff]
  · exact (positions u j h).1
  exact (positions u j h).2

theorem address (p : Supports f n B i j) (u : Flow.Program) (r : Nat) :
    let y := Flow.row f n B j u
    flash y u r i=(r==j) ∧ busy y u r i=decide (r<j) := by
  simpa only [endAt,Flow.earned,Flow.state,Nat.add_zero,Nat.zero_add] using
    allStages p u (Nat.zero_le r)

end Joint

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
