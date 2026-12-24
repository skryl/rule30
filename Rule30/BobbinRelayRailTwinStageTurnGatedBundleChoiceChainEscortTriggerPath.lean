import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortTriggerClock

/-!
Each dedicated path starts on its own raw high, independently of every other trigger sample. Even a direct hop from the activation time fits the Rule 30 light cone.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Trigger
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

variable {M : Machine} {x : Row} {d i r a b : Nat} {p : Point}

/-- Once triggered, each line has a fixed start and fixed stride. -/
def Data (x : Row) (d : Nat) (p : Point) :=
  ∃r : Fin d,∃a b : Fin (radix d),fires x d r a b ∧
    Ray (Launch.guide (width d) d r b) (Launch.guide (width d) d d a) p

theorem route (h : Supports M) (f : Live x M i) (l : x 408=false) :
    Data x M.d p ↔ ∃q,Launch.flight (width M.d) M.d (i%M.d)
      (Charged.line M i).b (Charged.line M i).a q=p := by
  rw [←along _ (Launch.initialPath (width M.d) M.d (i%M.d)
    (Charged.line M i).b (Charged.line M i).a) (Launch.follows _ _ _ _ _)]
  constructor
  · rintro ⟨r,a,b,y,z⟩
    obtain ⟨_,p₁,p₂,p₃⟩ := (pulse h f r.isLt a.isLt b.isLt).mp y
    rw [p₁,p₂,p₃] at z
    exact z
  intro y
  have u : ¬M.done i := fun e => Bool.false_ne_true (l.symm.trans ((stop h f).mpr e))
  have m := Nat.mod_lt i M.pos
  exact ⟨⟨_,m⟩,⟨_,(h i).1⟩,⟨_,(h i).2⟩,
    (pulse h f m (h i).1 (h i).2).mpr ⟨u,rfl,rfl,rfl⟩,y⟩

def emit (d r a b : Nat) : Point := (326940*rank d r a b,326940*rank d r a b)

theorem safe (h : Supports M) (s : Launch.Tall M) (f : Live x M i) (v : r<M.d)
    (y : a<radix M.d) (z : b<radix M.d) (t : fires x M.d r a b) :
    localStep (emit M.d r a b) ∧
    Junction.link (emit M.d r a b) (Launch.guide (width M.d) M.d r b) ∧
    localStep (Launch.guide (width M.d) M.d M.d a) := by
  obtain ⟨e,_,_,p⟩ := (pulse h f v y z).mp t
  have b₁ : 3≤b := p.symm ▸ s i e
  have q := (Launch.launch (wide M.d) b₁ M.d r).2
  have l := startTime v y z
  refine ⟨?_,?_,Launch.dataStride ..⟩
  · unfold localStep emit;dsimp;omega
  dsimp only [Junction.link,Junction.hop,Launch.rest,localStep,Flow.Paths.join,emit] at *
  obtain ⟨u,t⟩ := q
  have e₁ := congrArg Prod.fst t
  have e₂ := congrArg Prod.snd t
  dsimp only at e₁ e₂
  refine ⟨by omega,?_⟩
  apply Prod.ext <;> dsimp only <;> omega

end Escort.Trigger

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
