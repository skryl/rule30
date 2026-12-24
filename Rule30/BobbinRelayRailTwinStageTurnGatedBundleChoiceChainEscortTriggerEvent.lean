import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortTriggerHistory

/-!
Every genuine arrival has exactly one high among the sampled slots. It is either the immediate halt or the unambiguous activation of one fixed ray.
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

variable {M : Machine} {i n : Nat} {x : Row}

def seen (x : Row) (d : Nat) :=
  ∃k p,Meet x d k p ∧ tap x p=true

theorem event (h : Supports M) (g : Growing M) (s : 2≤M.d)
    (f : Live x M i) : seen x M.d ↔ Halts M.next M.done i := by
  constructor
  · rintro ⟨k,p,r,t⟩
    exact ⟨k,(atStop h g s f r).mp t⟩
  rintro ⟨k,t⟩
  have w (j : Nat) : seen x M.d ∨ ∃p,Meet x M.d j p := by
    induction j with
    | zero => exact .inr ⟨_,.first⟩
    | succ j ih =>
      rcases ih with y|⟨p,r⟩
      · exact .inl y
      cases a : tap x p with
      | true => exact .inl ⟨j,p,r,a⟩
      | false =>
        obtain ⟨_,y,_⟩ := continues h g s f r a
        exact .inr ⟨_,y⟩
  rcases w k with y|⟨p,r⟩
  · exact y
  exact ⟨_,_,r,(atStop h g s f r).mpr t⟩

theorem atVisit {p : Point} {k j : Nat} (h : Supports M) (g : Growing M) (s : 2≤M.d)
    (f : Live x M i) (r : Meet x M.d k p) (b : 15*j+2≤width M.d) :
    let n := iterateSource M.next i k
    Rule30.run x (p.1+326940*j) (Launch.site p)=
      Rule30.run x p.1 (Launch.site p-↑(326940*j : Nat)) ∧
    (Rule30.run x (p.1+326940*j) (Launch.site p)=true ↔ 15*j=card M n) := by
  have u := (history h g s f r).1
  have a := delayed h u b
  have y : Rule30.run (Flow.Relay.move x p) (326940*j) 408=
      Rule30.run x (p.1+326940*j) (Launch.site p) := by
    rw [Flow.Relay.move,Flow.resumed,Launch.site,Int.add_comm 408]
  have z : read (Flow.Relay.move x p) (15*j)=
      Rule30.run x p.1 (Launch.site p-↑(326940*j : Nat)) := by
    rw [read,Flow.Relay.move,Flow.view,Launch.site]
    congr 1
    omega
  dsimp only
  rw [←y,a,raw h u b]
  exact ⟨z,Iff.rfl⟩

theorem uniqueBit {p : Point} {k : Nat} (h : Supports M) (g : Growing M) (s : 2≤M.d)
    (f : Live x M i) (r : Meet x M.d k p) :
    ∃j,15*j+2≤width M.d ∧
      ∀t,15*t+2≤width M.d →
        (Rule30.run x (p.1+326940*t) (Launch.site p)=true ↔ t=j) := by
  let n := iterateSource M.next i k
  have b : card M n+2≤width M.d := by simpa [page] using capacity h n 0
  have e : ∃j,card M n=15*j := by
    by_cases t : M.done n
    · exact ⟨0,(zero M n).mpr t⟩
    rw [stated t]
    exact ⟨_,rfl⟩
  obtain ⟨j,e⟩ := e
  refine ⟨j,by omega,?_⟩
  intro t l
  rw [(atVisit h g s f r l).2]
  change 15*t=card M n ↔ _
  omega

end Escort.Trigger

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
