import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortRoute

/-!
Every d-th point on the new clock ray already has the matching whole-row invariant.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

variable {M : Machine} {x : Row} {G i : Nat} {p : Point}

theorem after (h : Room M G) (v : 2≤G) (f : repeatable x M G i) (n : Nat) :
    repeatable (Flow.Relay.move x (guide G M.d i (M.d*n))) M G n := by
  have e := clockBalance v M.d i (M.d*n)
  rw [(forms G M.d 0 0 i 0 (M.d*n)).2,←Tandem.shape]
  apply Tandem.restore h f (Nat.le_add_right _ _)
  · rw [Tandem.cycle,Nat.add_mul]
    omega
  exact ⟨2*i+n,by rw [Nat.mul_add,Nat.mul_left_comm M.d 2 i,Nat.mul_assoc]⟩

theorem positive (h : Room M G) {m : Nat} (l : 0<m) :
    0<(guide G M.d i m).1 := by
  have e := Spine.forward (Balanced.positive h) l
  dsimp only [guide,Flow.Paths.join]
  omega

theorem returned (h : Room M G) (g : Growing M) (v : 2≤G) (f : repeatable x M G i)
    (r : route x G M.d p) :
    0<p.1 ∧ repeatable (Flow.Relay.move x p) M G (M.next i) := by
  obtain ⟨l,rfl⟩ := (result h g v f).mp r
  exact ⟨positive h (Nat.mul_pos M.pos (Nat.zero_lt_of_lt (Spine.rising g l).1)),
    after h v f _⟩

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
