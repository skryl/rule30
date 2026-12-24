import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortGuardRunHistory

/-!
On every valid visit, all earlier pairs are 11. At the physical first split a single low at the near site is equivalent to the next source state being terminal. The reference has no role after that observation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.GuardRun
open Two.Residue (Machine)
open Balanced (scale beat)
open Flow.Paths (Point tap localStep)
open Spine (Growing)

variable {M : Machine} {i k : Nat} {x : Row} {p q : Point}

/-- The terminal observation uses the near bit itself at the first pair different from 11. -/
def seen (x : Row) (d : Nat) :=
  ∃k p q,Visit x d k p ∧ Out (Flow.Relay.move x p) d q ∧
    tap x (Flow.Paths.join p q)=false

theorem nearBit (h : Trigger.Supports M) (g : Fast M) (f : Live x M i)
    (l : ¬M.done i) (w : Visit x M.d k p) (u : Out (Flow.Relay.move x p) M.d q) :
    tap x (Flow.Paths.join p q)=false ↔ M.done (M.next (iterateSource M.next i k)) := by
  obtain ⟨s,b,_⟩ := history h g f l w
  have e (a : Point) : tap x a=(guard x a).1 := rfl
  rw [e,←raw,(turns h g s b).mp u,hit h g s b,←Trigger.zero]
  simp

theorem routeSpec (h : Trigger.Supports M) (g : Fast M) (f : Live x M i)
    (l : ¬M.done i) (w : Visit x M.d k p) :
    let j := iterateSource M.next i k
    (∀t<j/M.d,guard x (Flow.Paths.join p (path M j t))=(true,true)) ∧
    Out (Flow.Relay.move x p) M.d (strike M j) ∧
    (tap x (Flow.Paths.join p (strike M j))=false ↔ M.done (M.next j)) := by
  obtain ⟨s,b,_⟩ := history h g f l w
  have o := (turns h g s b).mpr rfl
  exact ⟨fun t m => (raw x p (path M (iterateSource M.next i k) t)).symm.trans (before h g s b m),o,nearBit h g f l w o⟩

theorem event (h : Trigger.Supports M) (g : Fast M) (f : Live x M i)
    (l : ¬M.done i) : seen x M.d ↔ Halts M.next M.done i := by
  constructor
  · rintro ⟨k,p,q,w,u,r⟩
    exact ⟨k+1,by rw [Spine.extend];exact (nearBit h g f l w u).mp r⟩
  rintro ⟨k,t⟩
  have cover (j : Nat) : seen x M.d ∨ ∃p,Visit x M.d j p := by
    induction j with
    | zero => exact .inr ⟨_,.first⟩
    | succ j ih =>
      rcases ih with y|⟨p,w⟩
      · exact .inl y
      obtain ⟨s,b,_⟩ := history h g f l w
      obtain ⟨_,u,z⟩ := routeSpec h g f l w
      by_cases a : M.done (M.next (iterateSource M.next i j))
      · exact .inl ⟨j,p,_,w,u,z.mpr a⟩
      exact .inr ⟨_,.next w u ((raw x p (strike M (iterateSource M.next i j))).symm.trans ((decision h g s b).2.mpr a))
        ((returning g b).mpr rfl)⟩
  rcases cover k with y|⟨_,w⟩
  · exact y
  exact False.elim ((history h g f l w).2.1 t)

end Escort.GuardRun

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
