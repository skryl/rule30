import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortTriggerMeeting

/-!
All visits belong to a single unmodified Rule 30 orbit. Each triggers exactly its own program address and the next contact is unique.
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

variable {M : Machine} {d i k : Nat} {x : Row} {p q : Point}

inductive Meet (x : Row) (d : Nat) : Nat → Point → Prop
  | first : Meet x d 0 (0,0)
  | later {k p q} : Meet x d k p → tap x p=false →
      Data (Flow.Relay.move x p) d q → Clock (Flow.Relay.move x p) (width d) d q →
      Meet x d (k+1) (Flow.Paths.join p q)

theorem history (h : Supports M) (g : Growing M) (s : 2≤M.d)
    (f : Live x M i) (r : Meet x M.d k p) :
    Live (Flow.Relay.move x p) M (iterateSource M.next i k) ∧ k≤p.1 := by
  induction r with
  | first =>
    rw [Flow.Relay.move,Flow.startView]
    exact ⟨f,Nat.le_refl _⟩
  | later _ a b c ih =>
    rw [Catch.raw] at a
    obtain ⟨l,y⟩ := again h g s ih.1 a b c
    rw [←Flow.Relay.joined,Spine.extend]
    refine ⟨y,?_⟩
    dsimp only [Flow.Paths.join]
    have := ih.2
    omega

theorem unique (h : Supports M) (g : Growing M) (s : 2≤M.d)
    (f : Live x M i) (r : Meet x M.d k p) (t : Meet x M.d k q) : p=q := by
  induction r generalizing q with
  | first => cases t;rfl
  | @later k p z w l a b ih =>
    cases t with
    | later r _ c e =>
      obtain rfl := ih r
      rw [Catch.raw] at l
      rw [((position h g s (history h g s f w).1 l).mp ⟨a,b⟩),((position h g s (history h g s f w).1 l).mp ⟨c,e⟩)]

theorem atStop (h : Supports M) (g : Growing M) (s : 2≤M.d)
    (f : Live x M i) (r : Meet x M.d k p) :
    tap x p=true ↔ M.done (iterateSource M.next i k) := by
  rw [Catch.raw]
  exact stop h (history h g s f r).1

theorem continues (h : Supports M) (g : Growing M) (s : 2≤M.d)
    (f : Live x M i) (r : Meet x M.d k p) (a : tap x p=false) :
    ∃q,Meet x M.d (k+1) (Flow.Paths.join p q) ∧ 0<q.1 := by
  have y := (history h g s f r).1
  have l := (Catch.raw x p).symm.trans a
  obtain ⟨b,c⟩ := (position (p:=landing M (iterateSource M.next i k)) h g s y l).mpr rfl
  exact ⟨_,.later r a b c,(again h g s y l b c).1⟩

end Escort.Trigger

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
