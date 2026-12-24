import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeEdge

/-!
Two neighboring sites observed over a finite time interval recover the whole comparison window.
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

variable {x y : Row} {z : Int} {T R L : Nat}

def sample (x : Row) (j : Int) (u : Nat) :=
  (Rule30.run x u j,Rule30.run x u (j+1))

private theorem westward (a b c d : Bool) : localRule a c d=localRule b c d → a=b := by
  decide +revert +kernel

theorem previous (h : ∀u≤L+1,sample x z u=sample y z u) :
    ∀u≤L,sample x (z-1) u=sample y (z-1) u := by
  intro u v
  obtain ⟨a,b⟩ := Prod.mk.inj (h u (by omega))
  have c := (Prod.mk.inj (h (u+1) (by omega))).1
  dsimp only [sample] at *
  rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,a,b] at c
  rw [show z-1+1=z by omega]
  exact Prod.ext (westward _ _ _ _ c) a

theorem backwards (h : ∀u≤L,sample x z u=sample y z u) :
    x (z-L)=y (z-L) := by
  induction L generalizing z with
  | zero => simpa [sample,Rule30.run] using (Prod.mk.inj (h 0 (Nat.le_refl 0))).1
  | succ n ih =>
    rw [show z-↑(n+1:Nat)=z-1-n by omega]
    exact ih (previous h)

theorem pair (m : Marked x z) (u : 0<R) (w : R≤2*T)
    (g : ∀i≤z,Flow.view x T R i=x i) (l : reach T R≤L) :
    ∃t≤L,sample x (z+L) t≠sample (Flow.view x T R) (z+L) t := by
  obtain ⟨i,q,a,b⟩ := raw m u w g
  apply Classical.byContradiction
  intro e
  have h : ∀t≤(z+L-i).toNat,sample x (z+L) t=sample (Flow.view x T R) (z+L) t := by
    intro t v
    exact Classical.byContradiction (fun r => e ⟨t,by omega,r⟩)
  have y := backwards h
  rw [show z+L-↑(z+L-i).toNat=i by omega] at y
  exact b y.symm

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
