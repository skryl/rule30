import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeDial

/-!
Locate the required ray by a bounded initial search. It only compares two finite spatial windows.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
open RingScan Carry Shadow.Control Counter Growth
set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 32000000

namespace Chain

namespace Escort.Wake
open Two.Residue (Machine)
open Balanced (Room bank scale beat linePort bounded payment Active)
open Flow.Paths (Point tap localStep)
open Junction (repeatable invoice)
open Spine (Growing)

namespace Dial

variable {x : Row} {s a b : Int} {D t n : Nat}

theorem prior (f : Different x D t a) :
    ∃s,a≤s ∧ Different x D 0 s := by
  apply Classical.byContradiction
  intro h
  have e : ∀t,∀s>a-1,ray x s (t+D)=ray x s t := by
    intro u
    induction u with
    | zero =>
      intro s l
      exact Classical.byContradiction (fun z => h ⟨s,by omega,z⟩)
    | succ u ih => exact forward ih
  exact f (e _ _ (by omega))

theorem blank (e : ∀z>b,x z=false) (t : Nat) : ∀z>b,ray x z t=false := by
  induction t with
  | zero => simpa [ray,Rule30.run] using e
  | succ t ih =>
    intro z v
    rw [update,ih _ v,ih _ (by omega),ih _ (by omega)]
    rfl

/-- Search a finite interval westwards once, at installation. -/
def seek (x : Row) (D : Nat) (b : Int) : Nat → Int
  | 0 => b
  | n+1 => if ray x b (0+D)=ray x b 0 then seek x D (b-1) n else b

theorem found (e : ∀z>b,ray x z (0+D)=ray x z 0)
    (l : b-↑n≤a) (v : Different x D 0 a) :
    let z := seek x D b n
    b-↑n≤z ∧ z≤b ∧ Rightmost x D 0 z := by
  induction n generalizing b with
  | zero =>
    have r : a≤b := Int.le_of_not_gt (fun y => v (e _ y))
    have y : a=b := by omega
    subst a
    exact ⟨by simp [seek],Int.le_refl _,v,e⟩
  | succ n ih =>
    dsimp only
    rw [seek]
    split
    · rename_i q
      have c : ∀z>b-1,ray x z (0+D)=ray x z 0 := by
        intro z t
        by_cases a : z=b
        · rwa [a]
        exact e z (by omega)
      obtain ⟨u,r,k⟩ := ih c (by omega)
      exact ⟨by omega,by omega,k⟩
    rename_i y
    exact ⟨by omega,Int.le_refl _,y,e⟩

end Dial

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
