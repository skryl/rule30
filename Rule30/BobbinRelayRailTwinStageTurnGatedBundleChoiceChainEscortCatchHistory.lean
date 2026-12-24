import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortCatchFixed

/-!
Direct statement on global spacetime samples. The contact at a given step is unique. Its one bit decides termination and a low guarantees another later contact.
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

namespace Catch
open Flow.Paths (join)

variable {M : Machine} {G d i k : Nat} {x : Row} {p q : Point}

inductive Meet (x : Row) (G d : Nat) : Nat → Point → Prop
  | first : Meet x G d 0 (0,0)
  | later {k p q} : Meet x G d k p → tap x p=false →
      Data (Flow.Relay.move x p) G d q → Clock (Flow.Relay.move x p) G d q →
      Meet x G d (k+1) (Flow.Paths.join p q)

theorem raw (x : Row) (p : Point) : tap x p=Flow.Relay.move x p 408 := by
  rw [tap,Flow.Relay.move,Flow.view,Int.add_comm]

theorem history (h : Room M G) (g : Growing M) (s : Halves M) (v : 2≤G)
    (f : Live x M G i) (r : Meet x G M.d k p) :
    Live (Flow.Relay.move x p) M G (iterateSource M.next i k) ∧ k≤p.1 := by
  induction r with
  | first =>
    rw [Flow.Relay.move,Flow.startView]
    exact ⟨f,Nat.le_refl _⟩
  | later _ a b c ih =>
    rw [raw] at a
    obtain ⟨l,y⟩ := resumed h g s v ih.1 a b c
    rw [←Flow.Relay.joined,Spine.extend]
    refine ⟨y,?_⟩
    dsimp only [Flow.Paths.join]
    have := ih.2
    omega

theorem unique (h : Room M G) (g : Growing M) (s : Halves M) (v : 2≤G)
    (f : Live x M G i) (r : Meet x G M.d k p) (t : Meet x G M.d k q) : p=q := by
  induction r generalizing q with
  | first => cases t;rfl
  | @later k p z w l a b ih =>
    cases t with
    | later r _ c e =>
      obtain rfl := ih r
      rw [raw] at l
      rw [((meeting h g s v (history h g s v f w).1 l).mp ⟨a,b⟩),((meeting h g s v (history h g s v f w).1 l).mp ⟨c,e⟩)]

theorem current (h : Room M G) (g : Growing M) (s : Halves M) (v : 2≤G)
    (f : Live x M G i) (r : Meet x G M.d k p) :
    tap x p=true ↔ M.done (iterateSource M.next i k) := by
  rw [raw]
  exact terminal (history h g s v f r).1

theorem again (h : Room M G) (g : Growing M) (s : Halves M) (v : 2≤G)
    (f : Live x M G i) (r : Meet x G M.d k p) (a : tap x p=false) :
    ∃q,Meet x G M.d (k+1) (Flow.Paths.join p q) ∧ 0<q.1 := by
  have y := (history h g s v f r).1
  have l := (raw x p).symm.trans a
  obtain ⟨b,c⟩ := (meeting (p:=next M G (iterateSource M.next i k)) h g s v y l).mpr rfl
  exact ⟨_,.later r a b c,(resumed h g s v y l b c).1⟩

end Catch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
