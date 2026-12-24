import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeChoice

/-!
The same two-site test works on any path whose steps hold or move one site west.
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

variable {x y : Row} {a : Nat → Int} {z : Int} {T R L : Nat}

def Walk (a : Nat → Int) := ∀t,a (t+1)=a t ∨ a (t+1)=a t-1
def viewAt (x : Row) (a : Nat → Int) (u : Nat) := sample x (a u) u

private theorem westStep (a b c d : Bool) : localRule a c d=localRule b c d → a=b := by
  decide +revert +kernel

theorem rewind (v : Walk a) (h : ∀u≤L+1,viewAt x a u=viewAt y a u) :
    ∀u≤L,viewAt x (fun t => a t-1) u=viewAt y (fun t => a t-1) u := by
  intro u l
  obtain ⟨p,q⟩ := Prod.mk.inj (h u (by omega))
  obtain ⟨b,c⟩ := Prod.mk.inj (h (u+1) (by omega))
  dsimp only [viewAt,sample] at *
  have g : Rule30.run x (u+1) (a u)=Rule30.run y (u+1) (a u) := by
    rcases v u with w|w
    · rwa [w] at b
    rwa [w,show a u-1+1=a u by omega] at c
  rw [Rule30.run,Rule30.run,Rule30.step,Rule30.step,p,q] at g
  rw [show a u-1+1=a u by omega]
  exact Prod.ext (westStep _ _ _ _ g) p

theorem reveal (v : Walk a) (h : ∀u≤L,viewAt x a u=viewAt y a u) :
    x (a 0-L)=y (a 0-L) := by
  induction L generalizing a with
  | zero => simpa [Rule30.run] using (Prod.mk.inj (h 0 (Nat.le_refl 0))).1
  | succ n ih =>
    have u : Walk (fun t => a t-1) := by
      intro t
      dsimp only
      rcases v t with e|e <;> omega
    rw [show a 0-↑(n+1:Nat)=a 0-1-n by omega]
    exact ih u (rewind v h)

theorem witness (m : Marked x z) (u : 0<R) (w : R≤2*T)
    (g : ∀i≤z,Flow.view x T R i=x i) (l : reach T R≤L)
    (v : Walk a) (b : a 0=z+L) :
    ∃t≤L,viewAt x a t≠viewAt (Flow.view x T R) a t := by
  obtain ⟨i,q,r,s⟩ := raw m u w g
  apply Classical.byContradiction
  intro e
  have h : ∀t≤(z+L-i).toNat,viewAt x a t=viewAt (Flow.view x T R) a t := by
    intro t p
    exact Classical.byContradiction (fun f => e ⟨t,by omega,f⟩)
  have y := reveal v h
  rw [show a 0-↑(z+L-i).toNat=i by omega] at y
  exact s y.symm

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
