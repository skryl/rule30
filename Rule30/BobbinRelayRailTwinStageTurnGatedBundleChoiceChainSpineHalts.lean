import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainSpineAction

/-!
The growing encoding preserves halting for arbitrary two-counter programs.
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

open Two.Ray (Table)
variable {m F : Nat}

theorem faithful (u : Table m) (c : Two.Ray.State m) (h : clean F) :
    Halts (compile u).next (compile u).done (encode F c) ↔
    Halts (Two.step u) (Two.stopped u) c := by
  constructor
  · rintro ⟨n,v⟩
    induction n generalizing F c with
    | zero => exact ⟨0,(test u F c).mp v⟩
    | succ n ih =>
      by_cases s : Two.stopped u c
      · exact ⟨0,s⟩
      rw [iterateSource,action u h c s] at v
      obtain ⟨t,w⟩ := ih _ (multiply h) v
      exact ⟨t+1,w⟩
  rintro ⟨n,v⟩
  induction n generalizing F c with
  | zero => exact ⟨0,(test u F c).mpr v⟩
  | succ n ih =>
    by_cases s : Two.stopped u c
    · exact ⟨0,(test u F c).mpr s⟩
    obtain ⟨t,w⟩ := ih (Two.step u c) (multiply h) v
    exact ⟨t+1,by rw [iterateSource,action u h c s];exact w⟩

end Spine

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
