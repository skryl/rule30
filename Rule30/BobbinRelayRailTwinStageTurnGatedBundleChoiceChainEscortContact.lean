import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortChase

/-!
There is exactly one contact of the turned probes at the same tick and site.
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

variable {G d a i t c m : Nat}

theorem steps (p : 0<d) (a c i t : Nat) :
    frames d a c i t=2*d*i+(c+a*t) ↔ t=i := by
  have e : 2*d=(2*d-1)+1 := by omega
  have u := congrArg (·*i) e
  dsimp only at u
  rw [Nat.succ_mul (2*d-1)] at u
  rw [frames,span,Nat.add_mul]
  constructor
  · intro v
    exact Nat.eq_of_mul_eq_mul_left (show 0<2*d-1 by omega) (by omega)
  intro v
  subst t
  omega

theorem contact (g : 2≤G) (p : 0<d) :
    chase G d a c i t=guide G d i m ↔ t=i ∧ m=c+a*i := by
  have x := dataBalance g d a c i t
  have y := clockBalance g d i m
  obtain ⟨u,v⟩ := forms G d a c i t m
  rw [u,v,Balanced.same (by omega)]
  constructor
  · rintro ⟨h₁,h₂⟩
    rw [h₁,h₂] at x
    have q : m=c+a*t := by omega
    rw [q] at h₁
    obtain rfl := (steps p a c i t).mp h₁
    exact ⟨rfl,q⟩
  rintro ⟨rfl,rfl⟩
  have r := (steps p a c t t).mpr rfl
  rw [r] at x
  exact ⟨r,by omega⟩

theorem sameCell (x y : Point) :
    x=y ↔ x.1=y.1 ∧ (↑x.1+408-↑x.2 : Int)=↑y.1+408-↑y.2 := by
  rw [Prod.ext_iff]
  omega

theorem collision (g : 2≤G) (p : 0<d) :
    let x := chase G d a c i t
    let y := guide G d i m
    x.1=y.1 ∧ (↑x.1+408-↑x.2 : Int)=↑y.1+408-↑y.2 ↔ t=i ∧ m=c+a*i := by
  dsimp only
  rw [←sameCell,contact g p]

end Escort

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
