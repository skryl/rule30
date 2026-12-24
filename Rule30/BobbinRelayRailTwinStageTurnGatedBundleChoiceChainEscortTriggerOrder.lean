import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortTriggerAddress

/-!
Uniformly assign an address to every possible multiplier, constant and input residue. Address zero means stop.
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
open Launch (guide flight)
open Spine (Growing)

variable {M : Machine} {i j : Nat}

/-- All physical lines of the accelerated counter compiler fit this bound. -/
def Supports (M : Machine) := ∀i,
  (Charged.line M i).a<radix M.d ∧ (Charged.line M i).b<radix M.d

def card (M : Machine) (i : Nat) :=
  match M.lookup i with
  | none => 0
  | some p => address M.d (i%M.d) p.a p.b

def page (M : Machine) (i : Nat) : Flow.Program := fun k => card M (k+i)

theorem supported {m : Nat} (u : Two.Ray.Table m) : Supports (Spine.compile u) := by
  intro i
  obtain ⟨_,a,b⟩ := Spine.boundedLine u i
  have := (Spine.compile u).pos
  unfold radix
  omega

theorem zero (M : Machine) (i : Nat) : card M i=0 ↔ M.done i := by
  rw [card,Machine.done]
  cases M.lookup i <;> simp [address,rank] <;> omega

theorem stated (l : ¬M.done i) :
    card M i=address M.d (i%M.d) (Charged.line M i).a (Charged.line M i).b := by
  rw [card,Charged.line]
  cases e : M.lookup i with
  | none => exact False.elim (l e)
  | some _ => rfl

theorem capacity (h : Supports M) (i : Nat) : Fits (width M.d) (page M i) := by
  intro k
  rw [page]
  by_cases t : M.done (k+i)
  · rw [(zero M _).mpr t,width];omega
  rw [stated t]
  exact small (Nat.mod_lt _ M.pos) (h _).1 (h _).2

theorem sameCard (e : i%M.d=j%M.d) : card M i=card M j := by
  have y : M.lookup i=M.lookup j := congrArg M.rows (Fin.ext e)
  rw [card,card,y,e]

theorem samePage (e : i%M.d=j%M.d) : page M i=page M j := by
  funext k
  apply sameCard
  rw [Nat.add_mod,e,←Nat.add_mod]

theorem shifted (M : Machine) (i j : Nat) :
    Flow.after (page M i) j=page M (j+i) := by
  funext k
  rw [Flow.after,page,page,Nat.add_assoc]

end Escort.Trigger

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
