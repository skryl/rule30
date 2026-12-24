import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortPair

/-!
Each genuine meeting leaves a fresh origin on the same orbit.
The independent clock ray by itself admits every candidate.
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

variable {M : Machine} {x : Row} {p q : Point} {G d i n : Nat}

inductive Visit (x : Row) (G d : Nat) : Nat → Point → Prop
  | first : Visit x G d 0 (0,0)
  | next {k p u} : Visit x G d k p →
      Data (Flow.Relay.move x p) G d u → Clock (Flow.Relay.move x p) G d u →
      Visit x G d (k+1) (Flow.Paths.join p u)

theorem history (h : Room M G) (g : Growing M) (v : 2≤G)
    (f : repeatable x M G i) (r : Visit x G M.d n p) :
    let j := iterateSource M.next i n
    repeatable (Flow.Relay.move x p) M G j ∧ n≤p.1 ∧ i+n≤j := by
  induction r with
  | first =>
    dsimp only [Flow.Relay.move,iterateSource]
    rw [Flow.startView]
    exact ⟨f,Nat.le_refl _,Nat.le_refl _⟩
  | next _ a b ih =>
    obtain ⟨u,y,l⟩ := ih
    obtain ⟨k,t⟩ := returned h g v u (paired.mp ⟨a,b⟩)
    have s := (Spine.rising g ((position h g v u).mp ⟨a,b⟩).1).1
    dsimp only
    rw [Spine.extend,←Flow.Relay.joined]
    exact ⟨t,by dsimp only [Flow.Paths.join];omega,by omega⟩

theorem continuation (h : Room M G) (g : Growing M) (v : 2≤G)
    (f : repeatable x M G i) (r : Visit x G M.d n p)
    (l : ¬M.done (iterateSource M.next i n)) :
    ∃u,Data (Flow.Relay.move x p) G M.d u ∧ Clock (Flow.Relay.move x p) G M.d u ∧
      Visit x G M.d (n+1) (Flow.Paths.join p u) := by
  obtain ⟨a,b⟩ := (position (p:=next M G (iterateSource M.next i n)) h g v
    (history h g v f r).1).mpr ⟨l,rfl⟩
  exact ⟨_,a,b,.next r a b⟩

theorem unique (h : Room M G) (g : Growing M) (v : 2≤G)
    (f : repeatable x M G i) (r : Visit x G M.d n p) (s : Visit x G M.d n q) : p=q := by
  induction r generalizing q with
  | first => cases s;rfl
  | @next k p u t a b ih =>
    cases s with
    | next w c e =>
      obtain rfl := ih w
      have y := history h g v f t
      rw [((position h g v y.1).mp ⟨a,b⟩).2,((position h g v y.1).mp ⟨c,e⟩).2]

theorem candidates (h : Room M G) (v : 2≤G) (f : repeatable x M G i) (n : Nat) :
    let u := guide G M.d i (M.d*n)
    Clock x G M.d u ∧ repeatable (Flow.Relay.move x u) M G n :=
  ⟨clockPath.mpr ⟨i,M.d*n,(ready h f).mpr rfl,rfl⟩,after h v f n⟩

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
