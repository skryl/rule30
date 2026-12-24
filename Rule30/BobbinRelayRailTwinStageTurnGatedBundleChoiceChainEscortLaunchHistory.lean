import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortLaunchRate

/-!
Complete visit histories on one unmodified orbit. Every low releases the two paths again, with exactly one next meeting.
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

variable {M : Machine} {G d i k : Nat} {x : Row} {p q : Point}

inductive Meet (x : Row) (G d : Nat) : Nat → Point → Prop
  | first : Meet x G d 0 (0,0)
  | later {k p q} : Meet x G d k p → tap x p=false →
      Data (Flow.Relay.move x p) G d q → Clock (Flow.Relay.move x p) G d q →
      Meet x G d (k+1) (Flow.Paths.join p q)

theorem history (h : Room M G) (g : Growing M) (v : 2≤G) (s : 2≤M.d)
    (f : Live x M G i) (r : Meet x G M.d k p) :
    Live (Flow.Relay.move x p) M G (iterateSource M.next i k) ∧ k≤p.1 := by
  induction r with
  | first =>
    rw [Flow.Relay.move,Flow.startView]
    exact ⟨f,Nat.le_refl _⟩
  | later _ a b c ih =>
    rw [Catch.raw] at a
    obtain ⟨l,y⟩ := again h g v s ih.1 a b c
    rw [←Flow.Relay.joined,Spine.extend]
    refine ⟨y,?_⟩
    dsimp only [Flow.Paths.join]
    have := ih.2
    omega

theorem unique (h : Room M G) (g : Growing M) (v : 2≤G) (s : 2≤M.d)
    (f : Live x M G i) (r : Meet x G M.d k p) (t : Meet x G M.d k q) : p=q := by
  induction r generalizing q with
  | first => cases t;rfl
  | @later k p z w l a b ih =>
    cases t with
    | later r _ c e =>
      obtain rfl := ih r
      rw [Catch.raw] at l
      rw [((position h g v s (history h g v s f w).1 l).mp ⟨a,b⟩),((position h g v s (history h g v s f w).1 l).mp ⟨c,e⟩)]

theorem atStop (h : Room M G) (g : Growing M) (v : 2≤G) (s : 2≤M.d)
    (f : Live x M G i) (r : Meet x G M.d k p) :
    tap x p=true ↔ M.done (iterateSource M.next i k) := by
  rw [Catch.raw]
  exact test h (history h g v s f r).1

theorem continues (h : Room M G) (g : Growing M) (v : 2≤G) (s : 2≤M.d)
    (f : Live x M G i) (r : Meet x G M.d k p) (a : tap x p=false) :
    ∃q,Meet x G M.d (k+1) (Flow.Paths.join p q) ∧ 0<q.1 := by
  have y := (history h g v s f r).1
  have l := (Catch.raw x p).symm.trans a
  obtain ⟨b,c⟩ := (position (p:=next M G (iterateSource M.next i k)) h g v s y l).mpr rfl
  exact ⟨_,.later r a b c,(again h g v s y l b c).1⟩

end Launch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
