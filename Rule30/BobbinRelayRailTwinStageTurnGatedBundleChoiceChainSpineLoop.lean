import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineRoute

/-!
Halting equality for the external line test. The observer never
counts completed visits or predicts their duration.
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

variable {M : Machine} {x : Row} {G i : Nat} {p : Point}

inductive Ends (x : Row) (G d : Nat) : Point → Prop
  | hit {p} : stop x G d p → Ends x G d p
  | later {p q} : route x G d p q → Ends x G d q → Ends x G d p

theorem equivalent (h : Room M G) (g : Growing M) (v : 2≤G) (f : Live x M G i p) :
    Ends x G M.d p ↔ Halts M.next M.done i := by
  constructor
  · intro r
    induction r generalizing i with
    | hit e => exact ⟨0,(stopped h v f).mp e⟩
    | later u _ ih =>
      obtain ⟨n,y⟩ := ih (returned h g v f u).2
      exact ⟨n+1,y⟩
  rintro ⟨n,r⟩
  induction n generalizing i p with
  | zero => exact .hit ((stopped h v f).mpr r)
  | succ n ih =>
    by_cases e : M.done i
    · exact .hit ((stopped h v f).mpr e)
    have a := advance h g e v f
    exact .later ((result h g v f).mpr ⟨e,rfl⟩) (ih a r)

def rowAt (M : Machine) (G i : Nat) := Balanced.inputRow M G (M.d*i)

theorem execute (h : Room M G) (g : Growing M) (v : 2≤G) (i : Nat) :
    Ends (rowAt M G i) G M.d (0,0) ↔ Halts M.next M.done i :=
  equivalent h g v (initial M G i)

end Spine

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
