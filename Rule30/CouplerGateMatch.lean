import Rule30.CouplerGateHead

/-! A raw marker in four head samples around an aligned window.
On an infinite run every matching window necessarily hands off to
a true-half sweep. Conversely every nonempty true-half sweep has
the marker, including the sweep that is about to drain. -/
namespace Rule30.Coupler.Gate
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin
open Weave (Machine letter middle record clock)
open Track (machine)
open Return (table prog begin atStep)
set_option maxHeartbeats 450000
set_option maxRecDepth 7400
set_option Elab.async false

def Marker (P u : Word) (i : Nat) :=
  i%8=0 ∧ hit P u (i+2) ∧ hit P u (i+12)

variable {P u : Word}

def Endless (P u : Word) := ∀k,(epoch P u k).2≠[]

theorem cover (f : Endless P u) (j : Nat) : ∃k,date P u k≤j ∧ j<date P u (k+1) := by
  have p (k : Nat) : date P u k<date P u (k+1) := by
    have := List.length_pos_iff.mpr (f k)
    rw [duration,chunk,List.length_append,Weave.length];omega
  induction j with
  | zero => exact ⟨0,Nat.zero_le _,p 0⟩
  | succ j ih =>
    obtain ⟨k,l,h⟩ := ih
    by_cases e : j+1=date P u (k+1)
    · rw [e];exact ⟨_,Nat.le_refl _,p _⟩
    exact ⟨k,by omega,by omega⟩

theorem aligned (P u : Word) (k : Nat) : date P u k%4=0 := by
  have e := residue P u k
  omega

theorem matchOnly (g : P≠[]) (f : Endless P u) {j : Nat} (m : Marker P u j) :
    ∃ k,date P u k=j+12 ∧ (epoch P u k).1=true := by
  obtain ⟨k,h,z⟩ := cover f j
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [duration] at z
  have e := aligned P u k
  have r := aligned P u (k+1)
  rw [duration] at r
  obtain ⟨y,v,t⟩ := m
  rw [Nat.add_assoc,here P u k _ (by omega)] at v
  obtain ⟨h₁,h₂⟩ := outside g (f k) (i:=d) (by omega) (by omega) v
  have l : d+12=(chunk P (epoch P u k)).length := by
    apply Nat.le_antisymm h₁
    apply Nat.le_of_not_gt
    intro x
    rw [Nat.add_assoc,here P u k _ (by omega)] at t
    exact h₂ x t
  have b : date P u (k+1)=date P u k+d+12 := by rw [duration,←l,Nat.add_assoc]
  refine ⟨_,b,?_⟩
  have a := residue P u (k+1)
  cases q : (epoch P u (k+1)).1
  · rw [q,Bool.toNat_false] at a;omega
  rfl

theorem before (g : P≠[]) {k : Nat} (h : (epoch P u k).1=true)
    (e : (epoch P u k).2≠[]) : ∃ j,Marker P u j ∧ date P u k=j+12 := by
  cases k with
  | zero => contradiction
  | succ k =>
    have a := residue P u (k+1)
    rw [h,Bool.toNat_true,duration] at a
    have z : (epoch P u k).2≠[] := Track.prior (machine P) (false,u) (k+1) e k (by omega)
    obtain ⟨i,y,l⟩ := terminal g z
    have t : date P u (k+1)=date P u k+i+12 := by rw [duration,y,Nat.add_assoc]
    refine ⟨_,⟨by omega,?_,?_⟩,t⟩
    · rw [Nat.add_assoc,here P u k _ (by omega)];exact l
    rw [←t]
    exact first _ _ _ e

end Rule30.Coupler.Gate
