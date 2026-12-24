import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortCatchHistory

/-!
A direct high at an actual meeting is necessary and sufficient for halting. Each positive odd candidate also gives a high for the clock alone, so the meeting condition cannot be dropped.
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

variable {M : Machine} {G i n : Nat} {x : Row}

def seen (x : Row) (G d : Nat) :=
  ∃k p,Meet x G d k p ∧ tap x p=true

theorem event (h : Room M G) (g : Growing M) (s : Halves M) (v : 2≤G)
    (f : Live x M G i) : seen x G M.d ↔ Halts M.next M.done i := by
  constructor
  · rintro ⟨k,p,r,t⟩
    exact ⟨k,(current h g s v f r).mp t⟩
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
        obtain ⟨_,y,_⟩ := again h g s v f r a
        exact .inr ⟨_,y⟩
  rcases w k with y|⟨p,r⟩
  · exact y
  exact ⟨_,_,r,(current h g s v f r).mpr t⟩

theorem detector (p : Two.CM.Table) (c : Two.CM.State) :
    seen (installed (Charged.instanceCode p c)) width program.d ↔ Two.CM.Terminates p c := by
  have f := initial (Charged.instanceCode p c)
  exact (event admissible.1 admissible.2.1 admissible.2.2.1 admissible.2.2.2 f).trans
    ((equivalent admissible.1 admissible.2.1 admissible.2.2.1 admissible.2.2.2 f).symm.trans
      (correct p c))

theorem alternative (h : Room M G) (g : Growing M) (s : Halves M) (v : 2≤G)
    (f : repeatable x M G i) (u : 0<i) (l : ¬M.done i) (t : 0<n) :
    let y := shore x G
    let p := arrive G M.d i n
    Clock y G M.d p ∧ (tap y p=true ↔ n%2=1) ∧
      (Data y G M.d p ↔ n=M.next i) := by
  have a : 0<M.d/2 := by have := M.pos;have := s.1;omega
  have b : 0<M.d/2*n := Nat.mul_pos a t
  have c : Clock (shore x G) G M.d (arrive G M.d i n) := by
    refine (clockPath h v f u).mpr ⟨M.d/2*n-1,?_⟩
    rw [Nat.sub_add_cancel b]
    rfl
  refine ⟨c,?_,?_⟩
  · rw [raw,(reports h g s v f n).1,bne_iff_ne]
    omega
  constructor
  · intro y
    have r := congrArg Prod.snd ((position h g s v f u l).mp ⟨y,c⟩)
    rw [next,arrive,arrive,(forms G M.d 0 0 i 0 _).2,(forms G M.d 0 0 i 0 _).2,
      Spine.formula,Spine.formula] at r
    exact Nat.eq_of_mul_eq_mul_left a (Nat.add_left_cancel
      (Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by decide) (Balanced.positive h)) r))
  intro e
  subst n
  exact ((position h g s v f u l).mpr rfl).1

end Catch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
