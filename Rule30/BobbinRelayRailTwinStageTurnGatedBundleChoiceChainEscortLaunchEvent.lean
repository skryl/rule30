import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortLaunchHistory

/-!
A high at a joint visit on the same orbit is necessary and sufficient for termination of the original two-counter machine.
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

variable {M : Machine} {G i n : Nat} {x : Row}

def seen (x : Row) (G d : Nat) :=
  ∃k p,Meet x G d k p ∧ tap x p=true

theorem event (h : Room M G) (g : Growing M) (v : 2≤G) (s : 2≤M.d)
    (f : Live x M G i) : seen x G M.d ↔ Halts M.next M.done i := by
  constructor
  · rintro ⟨k,p,r,t⟩
    exact ⟨k,(atStop h g v s f r).mp t⟩
  rintro ⟨k,t⟩
  have w (j : Nat) : seen x G M.d ∨ ∃p,Meet x G M.d j p := by
    induction j with
    | zero => exact .inr ⟨_,.first⟩
    | succ j ih =>
      rcases ih with y|⟨p,r⟩
      · exact .inl y
      cases a : tap x p with
      | true => exact .inl ⟨j,p,r,a⟩
      | false =>
        obtain ⟨_,y,_⟩ := continues h g v s f r a
        exact .inr ⟨_,y⟩
  rcases w k with y|⟨p,r⟩
  · exact y
  exact ⟨_,_,r,(atStop h g v s f r).mpr t⟩

theorem detector (p : Two.CM.Table) (c : Two.CM.State) :
    seen (installed (Charged.instanceCode p c)) width program.d ↔ Two.CM.Terminates p c := by
  have f := live (Charged.instanceCode p c)
  exact (event supports.1 supports.2.1 supports.2.2.1 supports.2.2.2.1 f).trans
    ((equivalent supports.1 supports.2.1 supports.2.2.1 supports.2.2.2.1 f).symm.trans
      (correct p c))

end Launch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
