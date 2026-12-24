import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortRestore

/-!
Arbitrarily many visits with a common origin for the two probes.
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

variable {M : Machine} {x : Row} {G i : Nat}

inductive Ends (G d : Nat) : Row → Prop
  | hit {x} : stop x G d → Ends G d x
  | later {x p} : route x G d p → Ends G d (Flow.Relay.move x p) → Ends G d x

theorem equivalent (h : Room M G) (g : Growing M) (v : 2≤G) (f : repeatable x M G i) :
    Ends G M.d x ↔ Halts M.next M.done i := by
  constructor
  · intro r
    induction r generalizing i with
    | hit e => exact ⟨0,(stopped h v f).mp e⟩
    | later u _ ih =>
      obtain ⟨n,y⟩ := ih (returned h g v f u).2
      exact ⟨n+1,y⟩
  rintro ⟨n,r⟩
  induction n generalizing i x with
  | zero => exact .hit ((stopped h v f).mpr r)
  | succ n ih =>
    by_cases e : M.done i
    · exact .hit ((stopped h v f).mpr e)
    have a := (result (p:=next M G i) h g v f).mpr ⟨e,rfl⟩
    exact .later a (ih (returned h g v f a).2 r)

theorem execute (h : Room M G) (g : Growing M) (v : 2≤G) (i : Nat) :
    Ends G M.d (Spine.rowAt M G i) ↔ Halts M.next M.done i :=
  equivalent h g v (Balanced.loadedRow ..)

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
