import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineHalts

/-!
All active rows, including those outside the intended encoding, have
strictly positive displacement and sufficiently large slope.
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

open Two.Ray (Label Table)
variable {m : Nat}

def Shape (m : Nat) (e : Two.Residue.Line) :=
  Two.Residue.radix m+2≤e.a ∧ e.a≤21*Two.Residue.radix m ∧
  e.a<e.b ∧ e.b<63*Two.Residue.radix m

theorem proper (q : Label m) {f b : Nat} (u : 2≤f) (v : f≤18) (t : b<f) :
    Shape m (lifted q f b) := by
  let n := m+1
  have p := q.isLt
  have r := Nat.mul_le_mul_left n (show 14≤7*f by omega)
  have s := Nat.mul_le_mul_left n (show 7*f≤126 by omega)
  have y := Nat.mul_lt_mul_of_pos_left
    (show 7*f<7*b+14*f-12 by omega) (show 0<n by unfold n;omega)
  have z := Nat.mul_le_mul_left n (show 7*b+14*f-12≤377 by omega)
  dsimp only [Shape,lifted,Two.Residue.line,Two.Residue.write,Two.Residue.radix]
  unfold n at *
  omega

theorem width (u : Table m) (i : Nat) (l : ¬(compile u).done i) :
    Shape m (Charged.line (compile u) i) := by
  have shape {r : Nat} (v : r<6) (j : Two.Instr (Label m)) (e : Two.Residue.Line)
      (t : order r j=some e) : Shape m e := by
    cases j <;> simp only [order] at t
    all_goals try split at t
    all_goals cases t
    all_goals exact proper _ (by decide) (by decide) (by omega)
  unfold Charged.line
  cases eq : (compile u).lookup i with
  | none => exact False.elim (l eq)
  | some e =>
    have y : i%(compile u).d/(m+1)<6 := by
      rw [Nat.div_lt_iff_lt_mul (by omega),Nat.mul_comm]
      exact Nat.mod_lt _ (compile u).pos
    exact shape y (u (Two.Residue.read m _)) _ eq

def budget (d : Nat) := 64*d*d+2

theorem growing (u : Table m) : Growing (compile u) := by
  intro i l
  obtain ⟨a,_,b,_⟩ := width u i l
  let M := compile u
  refine ⟨a,?_⟩
  change (Charged.line M i).a < (Charged.line M i).b at b
  have m := Nat.mul_lt_mul_of_pos_left b M.pos
  have y := Nat.mul_le_mul_left (Charged.line M i).a (Nat.le_of_lt (Nat.mod_lt i M.pos))
  rw [Nat.mul_comm _ M.d] at y
  change 0<gain M i
  rw [gain,offset,Junction.exactFee,Balanced.weight]
  omega

end Spine

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
