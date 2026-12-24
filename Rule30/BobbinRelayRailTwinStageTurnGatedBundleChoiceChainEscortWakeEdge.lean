import Rule30.BobbinRelayRailTwinStageTurnGatedBundleChoiceChainEscortWakeBack

/-!
A finite radius separates two translated starts at a marked periodic boundary.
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

variable {x : Row} {a b z : Int} {T R : Nat}

theorem spread (e : Covers x T R z) (u : 0<R) (w : R≤2*T)
    (l : a+R≤z) (v : b+R≤z) (p : ∀i,0<i → i≤↑(2*T:Nat) → x (a+i)=x (b+i)) :
    ∀i : Int,i≤0 → x (a+i)=x (b+i) := by
  have h : ∀n : Nat,x (a-n)=x (b-n) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      apply reproduce e u w (by omega) (by omega)
      intro i t r
      by_cases q : ↑n<i
      · rw [show a-↑n+i=a+(i-n) by omega,show b-↑n+i=b+(i-n) by omega]
        exact p _ (by omega) (by omega)
      have y := ih (↑n-i).toNat (by omega)
      rwa [show a-↑(↑n-i).toNat=a-↑n+i by omega,show b-↑(↑n-i).toNat=b-↑n+i by omega] at y
  intro i t
  have y := h (-i).toNat
  rwa [show a-↑(-i).toNat=a+i by omega,show b-↑(-i).toNat=b+i by omega] at y

def Marked (x : Row) (z : Int) :=
  ∃s : Nat,0<s ∧ (∀i<z,x (i-s)=x i) ∧ x (z-s)≠x z

def reach (T R : Nat) := 2^(2*T)+R

theorem broken (m : Marked x z) (u : 0<R) (w : R≤2*T) :
    ¬Covers x T R (z+↑(reach T R)) := by
  intro e
  obtain ⟨s,t,k,f⟩ := m
  obtain ⟨a,b,l,v,r,h⟩ := duplicate x z (2*T)
  have eq := spread e u w (a:=a) (b:=b) (by unfold reach;omega) (by unfold reach;omega) h
  have p := eq (z-b) (by omega)
  have q := eq (z-↑s-b) (by omega)
  have y := k (a+(z-b)) (by omega)
  rw [show a+(z-↑s-b)=a+(z-b)-↑s by omega,show b+(z-↑s-b)=z-↑s by omega] at q
  rw [show b+(z-b)=z by omega] at p
  exact f (q.symm.trans (y.trans p))

theorem raw (m : Marked x z) (u : 0<R) (w : R≤2*T)
    (g : ∀i≤z,Flow.view x T R i=x i) :
    ∃i : Int,z<i ∧ i≤z+↑(reach T R) ∧ Flow.view x T R i≠x i := by
  apply Classical.byContradiction
  intro a
  apply broken m u w
  intro i h
  by_cases p : i≤z
  · exact g i p
  exact Classical.byContradiction (fun q => a ⟨i,by omega,h,q⟩)

end Escort.Wake

end Chain

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Twin.Stage.Turn.Gated.Bundle.Choice
