import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortLaunchClock

/-!
The other trajectory waits at home to read the local program, then follows a single straight sequence of strides. The return states coincide at exactly one location.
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

variable {M : Machine} {x : Row} {G d i a b : Nat} {p : Point}

def Data (x : Row) (G d : Nat) (p : Point) :=
  ∃e : Fin G,∃z : Fin (G+1),∃w : Fin G,
    Fields x G e z w ∧ Ray (guide G d (digit e z) (term d w)) (guide G d d e) p

theorem dataPath (h : Room M G) (g : Growing M) (f : Live x M G i) (l : ¬M.done i) :
    Data x G M.d p ↔
      ∃q,flight G M.d (i%M.d) (Charged.line M i).b (Charged.line M i).a q=p := by
  rw [←along _ (initialPath G M.d (i%M.d) (Charged.line M i).b (Charged.line M i).a)
    (follows _ _ _ _ _)]
  obtain ⟨u,t⟩ := split g l
  constructor
  · rintro ⟨a,z,w,y,e⟩
    obtain ⟨e₁,e₂,e₃⟩ := (decoded h f l).mp y
    rw [e₁,e₂,e₃,u,t] at e
    exact e
  intro y
  have a₁ := (Spine.active h g l).2
  obtain ⟨z₁,w₁⟩ := (h.2 i).2
  refine ⟨⟨_,a₁⟩,⟨Balanced.weight M i,by omega⟩,⟨_,w₁⟩,(decoded h f l).mpr ⟨rfl,rfl,rfl⟩,?_⟩
  dsimp only
  rw [u,t]
  exact y

theorem value (l : ¬M.done i) :
    M.next i=(Charged.line M i).a*(i/M.d)+(Charged.line M i).b := by
  rw [Machine.next,Charged.line]
  cases e : M.lookup i with
  | none => exact False.elim (l e)
  | some _ => rfl

def next (M : Machine) (G i : Nat) := guide G M.d i (M.next i)

theorem position (h : Room M G) (g : Growing M) (v : 2≤G) (d₁ : 2≤M.d)
    (f : Live x M G i) (l : x 408=false) :
    Data x G M.d p ∧ Clock x G M.d p ↔ p=next M G i := by
  have a : ¬M.done i := fun e => Bool.false_ne_true (l.symm.trans ((test h f).mpr e))
  rw [dataPath h g f a,clockPath h v d₁ f]
  have m := Nat.mod_lt i M.pos
  constructor
  · rintro ⟨⟨q,e⟩,⟨j,y⟩⟩
    have w := ((contact v m).mp (e.trans y.symm)).2.2
    rw [←y,w,next,value a]
  rintro rfl
  have y := Nat.zero_lt_of_lt (Spine.rising g a).1
  refine ⟨⟨i/M.d,(contact v m).mpr ⟨rfl,rfl,value a⟩⟩,⟨M.next i-1,?_⟩⟩
  rw [Nat.sub_add_cancel y]
  rfl

end Launch

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
