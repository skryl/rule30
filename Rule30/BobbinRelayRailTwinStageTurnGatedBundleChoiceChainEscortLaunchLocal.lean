import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortLaunchData

/-!
After the bounded stationary command window, even the first data displacement is causal. A tall constant covers the waiting time.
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

namespace Launch

variable {M : Machine} {x : Row} {G d i a b r : Nat}

def rest (G : Nat) : Point := (horizon G,horizon G)

theorem outward (v : 2≤G) (d : Nat) :
    localStep (firstStep G d) ∧ localStep (clockStep G d) ∧
    localStep (back G) ∧ localStep (Spine.beam G 1) := by
  have q : localStep (clockStep G d) := Balanced.localBeat ..
  refine ⟨?_,q,?_,Balanced.localBeat ..⟩
  · dsimp only [localStep,firstStep] at *
    omega
  rw [back,Spine.beam,Spine.formula]
  dsimp only [localStep,Flow.Paths.join]
  omega

theorem dataStride (G d r b : Nat) : localStep (guide G d r b) := by
  rw [path]
  exact Balanced.localBeat ..

theorem launch (v : 2≤G) (t : 3≤b) (d r : Nat) :
    localStep (rest G) ∧ Junction.link (rest G) (guide G d r b) := by
  have l := Nat.mul_le_mul_left G (show 3≤(d-1)*r+b by omega)
  rw [path,Spine.formula]
  dsimp only [Junction.link,Junction.hop,rest,horizon,localStep,Flow.Paths.join]
  rw [Nat.mul_assoc 123360,Nat.mul_assoc 181116]
  refine ⟨by omega,by omega,?_⟩
  apply Prod.ext <;> dsimp <;> omega

def Tall (M : Machine) := ∀i,¬M.done i → 3≤(Charged.line M i).b

theorem supported {m : Nat} (u : Two.Ray.Table m) : Tall (Spine.compile u) := by
  intro i l
  obtain ⟨a,_,b,_⟩ := Spine.width u i l
  have e : 0<Two.Residue.radix m := (Spine.compile u).pos
  omega

theorem safe (h : Room M G) (g : Growing M) (v : 2≤G) (s : Tall M)
    (f : Live x M G i) (l : x 408=false) {z w : Nat} (e : Fields x G a z w) :
    Junction.link (rest G) (guide G M.d (digit a z) (term M.d w)) := by
  have q : ¬M.done i := fun b => Bool.false_ne_true (l.symm.trans ((test h f).mpr b))
  obtain ⟨rfl,rfl,rfl⟩ := (decoded h f q).mp e
  rw [(split g q).2]
  exact (launch v (s i q) _ _).2

end Launch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
