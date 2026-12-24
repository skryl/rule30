import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainBalancedFilm

/-!
The width bound holds uniformly across all compiled two-counter
programs. Alarm events agree with the state after each visit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Balanced
open Two.Residue (Machine)

open Flow.Paths (Point)
variable {m : Nat} {n : Nat} {x : Row} {p : Point}

theorem width (M : Machine) (i : Nat) (v : Charged.opcode M i≤3*M.d+1) :
    (Charged.line M i).a≤3*M.d := by
  unfold Charged.line
  cases y : M.lookup i with
  | none => change M.d≤3*M.d;omega
  | some z =>
    rw [Charged.opcode,y] at v
    change z.a+1≤3*M.d+1 at v
    change z.a≤3*M.d
    omega

theorem spacious (u : Two.Ray.Table m) :
    Room (Two.Residue.compile u) (Charged.scale (Two.Residue.compile u).d) := by
  let M := Two.Residue.compile u
  change Room M (Charged.scale M.d)
  unfold Charged.scale
  refine ⟨by omega,?_⟩
  intro i
  have c : Charged.opcode M i≤3*M.d+1 ∧ (Charged.line M i).b<3*M.d :=
    Charged.coefficient u i
  have t := Nat.mul_le_mul (width M i c.1) (Nat.le_of_lt (Nat.mod_lt i M.pos))
  rw [Nat.mul_comm (3*M.d) M.d] at t
  have y := Nat.mul_le_mul_left M.d (show (Charged.line M i).b-1≤3*M.d by omega)
  rw [weight,payment,fee]
  split <;> omega

theorem machine (u : Two.Ray.Table m) (c : Two.Ray.State m)
    (f : Active x (Two.Residue.compile u) (Charged.scale (Two.Residue.compile u).d) (Two.Residue.encode c)) :
    detects x (Charged.scale (Two.Residue.compile u).d) (Two.Residue.compile u).d ↔ Halts (Two.step u) (Two.stopped u) c :=
  (exact (spacious u) f).trans (Two.Residue.equivalent u c).symm

theorem stateAt (u : Two.Ray.Table m) (c : Two.Ray.State m)
    (f : Active x (Two.Residue.compile u) (Charged.scale (Two.Residue.compile u).d) (Two.Residue.encode c))
    (w : Visit x (Charged.scale (Two.Residue.compile u).d) (Two.Residue.compile u).d n p) :
    Active (Flow.Relay.move x p) (Two.Residue.compile u) (Charged.scale (Two.Residue.compile u).d)
      (Two.Residue.encode (iterateSource (Two.step u) c n)) := by
  rw [←Two.Residue.trajectory]
  exact (invariant (spacious u) f w).2

theorem cellAt (u : Two.Ray.Table m) (c : Two.Ray.State m)
    (f : Active x (Two.Residue.compile u) (Charged.scale (Two.Residue.compile u).d) (Two.Residue.encode c))
    (w : Visit x (Charged.scale (Two.Residue.compile u).d) (Two.Residue.compile u).d n p) :
    alarm (Flow.Relay.move x p) (Charged.scale (Two.Residue.compile u).d) ↔
      Two.stopped u (iterateSource (Two.step u) c n) :=
  (stops (spacious u) (stateAt u c f w)).trans (Two.Residue.test u _)

end Balanced

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
