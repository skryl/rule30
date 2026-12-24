import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainTandemPath

/-!
Unbounded iteration and the stop test for the synchronized controller.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Tandem
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

variable {M : Machine} {x y : Row} {G i : Nat} {b : Bool}

inductive Ends (G d : Nat) : Row → Row → Bool → Prop
  | hit {x y b} : stop x G d → Ends G d x y b
  | later {x y b p q} : route x y G d b p q →
      Ends G d (Flow.Relay.move x p) (Flow.Relay.move y q) false → Ends G d x y b

theorem equivalent (h : Room M G) (g : Growing M) (v : 2≤G) (f : Live x y M G i b) :
    Ends G M.d x y b ↔ Halts M.next M.done i := by
  constructor
  · intro r
    induction r generalizing i with
    | hit e => exact ⟨0,(finished h f.1).mp e⟩
    | later u _ ih =>
      obtain ⟨n,y⟩ := ih (returns h g v f u).2.2
      exact ⟨n+1,y⟩
  rintro ⟨n,r⟩
  induction n generalizing i x y b with
  | zero => exact .hit ((finished h f.1).mpr r)
  | succ n ih =>
    by_cases e : M.done i
    · exact .hit ((finished h f.1).mpr e)
    have a := (result (p:=home M G i) (q:=mirror M G i b) h g v f).mpr ⟨e,rfl,rfl⟩
    exact .later a (ih (returns h g v f a).2.2 r)

theorem initial (M : Machine) (G i : Nat) :
    Live (Spine.rowAt M G i) (Spine.rowAt M G i) M G i true :=
  ⟨Balanced.loadedRow ..,Balanced.loadedRow ..⟩

theorem execute (h : Room M G) (g : Growing M) (v : 2≤G) (i : Nat) :
    Ends G M.d (Spine.rowAt M G i) (Spine.rowAt M G i) true ↔ Halts M.next M.done i :=
  equivalent h g v (initial M G i)

end Tandem

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
