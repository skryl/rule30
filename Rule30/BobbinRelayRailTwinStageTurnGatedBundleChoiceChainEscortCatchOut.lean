import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortCatchTrail

/-!
First clock turn from a positive register, with causal bounds on both changes of offset.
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

namespace Catch
open Flow.Paths (join)

variable {M : Machine} {G d i : Nat} {x : Row} {p q : Point}

theorem away (h : Room M G) (f : repeatable x M G i) (l : 0<i) : x 408=true := by
  have t := Escort.clock h f (Nat.zero_le i)
  rw [(motion G M.d 0 0).1,bne_iff_ne.mpr (Nat.ne_of_lt l)] at t
  simpa [tap,Rule30.run] using t

theorem extend (v : 2≤G) (l : 0<d) (r : Nat) :
    mark G≤(beat G d r).2 ∧ localStep (inset G (beat G d r)) ∧
    localStep (west G (beat G d r)) := by
  have := Nat.le_mul_of_pos_right G l
  rw [Spine.formula]
  dsimp only [inset,west,Flow.Paths.join,localStep,mark]
  rw [Nat.mul_assoc 123360,Nat.mul_assoc 181116]
  omega

theorem reach (v : 2≤G) (l : 0<d) :
    mark G≤(clockStep G d).2 ∧ mark G≤(dataStep G d).2 :=
  ⟨(extend v (show 0<2*d by omega) _).1,(extend v (show 0<1 by decide) _).1⟩

theorem reverse (G : Nat) (p q : Point) :
    Flow.Paths.join p (west G q)=Flow.Paths.join (west G p) q := by
  simp [west,Flow.Paths.join,Nat.add_left_comm,Nat.add_assoc,Nat.add_comm]

theorem clockTurn (h : Room M G) (v : 2≤G)
    (f : repeatable x M G i) (l : 0<i)
    (r : first (shore x G) G (clockStep G M.d) p) :
    west G p=check G M.d i := by
  obtain ⟨j,a,t⟩ := Escort.clockTurn.mp (bypass (reach v M.pos).1 (away h f l) r)
  rw [←t,(ready h f).mp a]

theorem clockExists (h : Room M G) (v : 2≤G)
    (f : repeatable x M G i) (l : 0<i) :
    ∃p,first (shore x G) G (clockStep G M.d) p ∧ west G p=check G M.d i :=
  beginAt (reach v M.pos).1 (away h f l)
    (Escort.clockTurn.mpr ⟨_,(ready h f).mpr rfl,rfl⟩)

end Catch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
