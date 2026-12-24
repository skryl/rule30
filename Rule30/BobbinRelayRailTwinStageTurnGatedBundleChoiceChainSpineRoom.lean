import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineShape

/-!
An explicit table width that works uniformly for every program of
the given label count.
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

open Two.Ray (Table)
variable {m : Nat}

theorem boundedLine (u : Table m) (i : Nat) :
    let M := compile u
    Charged.opcode M i≤21*M.d+1 ∧
    (Charged.line M i).a≤21*M.d ∧
    (Charged.line M i).b<63*M.d := by
  let M := compile u
  by_cases l : M.done i
  · have e : M.lookup i=none := l
    have t := Nat.mod_lt i M.pos
    change Charged.opcode M i≤_ ∧ (Charged.line M i).a≤_ ∧ (Charged.line M i).b<_
    simp only [Charged.opcode,Charged.line,e,Option.getD_none]
    change 0≤21*M.d+1 ∧ M.d≤21*M.d ∧ i%M.d<63*M.d
    omega
  have a := width u i l
  have e : Charged.opcode M i=(Charged.line M i).a+1 := by
    unfold Charged.opcode Charged.line
    cases y : M.lookup i with
    | none => exact False.elim (l y)
    | some _ => rfl
  exact ⟨Nat.le_trans (Nat.le_of_eq e) (Nat.succ_le_succ a.2.1),a.2.1,a.2.2.2⟩

theorem room (u : Table m) :
    Room (compile u) (budget (compile u).d) := by
  let M := compile u
  change Room M (budget M.d)
  have f := Nat.le_mul_of_pos_right (64*M.d) M.pos
  rw [budget]
  refine ⟨by omega,?_⟩
  intro i
  obtain ⟨p,r,s⟩ : Charged.opcode M i≤21*M.d+1 ∧ (Charged.line M i).a≤21*M.d ∧
      (Charged.line M i).b<63*M.d := boundedLine u i
  have b := Nat.mul_le_mul r (Nat.le_of_lt (Nat.mod_lt i M.pos))
  have c := Nat.mul_le_mul_left M.d
    (show (Charged.line M i).b-1≤63*M.d by omega)
  rw [Nat.mul_comm M.d (63*M.d)] at c
  rw [Nat.mul_assoc 21] at b
  rw [Nat.mul_assoc 63] at c
  rw [Nat.mul_assoc 64,Balanced.weight,payment,Balanced.fee]
  rw [Nat.mul_assoc 64] at f
  split <;> omega

end Spine

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
