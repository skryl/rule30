import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortFlashInitial

/-!
The compiled two-counter interpreter advances fast enough for a 3-slot guard frame.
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

open Two.Ray (Label Table)
variable {M : Machine} {m i : Nat}

def Fast (M : Machine) := GuardRun.Fast M ∧
  ∀ i,¬M.done i → 2*M.d≤(Charged.line M i).a

theorem lower (q : Label m) {f : Nat} (b : Nat) (u : 2≤f) :
    2*Two.Residue.radix m≤(Spine.lifted q f b).a := by
  have t := Nat.mul_le_mul_left (m+1) (show 12≤7*f by omega)
  dsimp only [Spine.lifted,Two.Residue.line,Two.Residue.radix]
  omega

theorem scaled (u : Table m) : Fast (Spine.compile u) := by
  refine ⟨GuardRun.fast u,?_⟩
  intro i l
  have shape (r : Nat) (j : Two.Instr (Label m)) (e : Two.Residue.Line)
      (t : Spine.order r j=some e) : 2*Two.Residue.radix m≤e.a := by
    cases j <;> simp only [Spine.order] at t
    all_goals try split at t
    all_goals cases t
    all_goals exact lower _ _ (by decide)
  unfold Charged.line
  cases eq : (Spine.compile u).lookup i with
  | none => exact False.elim (l eq)
  | some e =>
    exact shape (i%(Spine.compile u).d/(m+1)) (u (Two.Residue.read m _)) e eq

theorem grows (g : Fast M) (l : ¬M.done i) : i<M.next i := (Spine.rising g.1.1 l).1

end Escort.Flash

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
