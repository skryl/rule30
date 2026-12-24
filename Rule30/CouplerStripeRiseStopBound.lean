import Rule30.CouplerStripeRiseStopGap

/-! A marker can be exceeded precisely when it belongs to the seed
rank sequence. A marker off that sequence bounds every visit,
including those that precede it. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Hit (x : Row) (i : Int) := ∃s : Nat,0<s ∧ Visit x (tick s) i

def Last (x : Row) (i : Int) := Hit x i ∧ ∀j,Hit x j → i≤j

variable {x : Row} {s m : Nat} {i j : Int}

theorem exceeds (p : Pivot.Enabled x) (a : Visit x (tick s) i) (k : Rank m i)
    (v : Nat) : ∃j,Visit x (tick (s+unit m v)) j ∧ j<i := by
  obtain ⟨j,b⟩ := visit p (show 0<s+unit m v by have := positive m v;omega)
  exact ⟨_,b,(compare p a b rfl k).2.1.mpr rfl⟩

theorem last (p : Pivot.Enabled x) (a : Hit x i) :
    Last x i ↔ ¬∃m,Rank m i := by
  obtain ⟨s,h,b⟩ := a
  constructor
  · rintro ⟨_,g⟩ ⟨m,k⟩
    obtain ⟨j,v,l⟩ := exceeds p b k 0
    have e := g j ⟨_,by omega,v⟩
    omega
  intro g
  refine ⟨⟨_,h,b⟩,?_⟩
  rintro j ⟨t,_,w⟩
  by_cases l : j<i
  · exact False.elim (g (distinct p w b l))
  omega

theorem Last.finite (a : Last x i) (p : Pivot.Enabled x) : ¬Wide x := by
  intro h
  obtain ⟨t,j,c,v,u⟩ := h i
  obtain ⟨n,w,rfl⟩ := (Track.exactClock p _).mp c
  have := a.2 j ⟨_,w,v⟩
  omega

theorem deepest (p : Pivot.Enabled x) (h : ¬Wide x) : ∃i,Last x i := by
  have w : ∃r : Int,∀j,Hit x j → r≤j := by
    apply Classical.byContradiction
    intro v
    apply h
    intro r
    apply Classical.byContradiction
    intro g
    apply v
    refine ⟨r,?_⟩
    rintro j ⟨s,l,u⟩
    by_cases e : j<r
    · exact False.elim (g ⟨_,j,(Track.exactClock p _).mpr ⟨s,l,rfl⟩,u,e⟩)
    omega
  obtain ⟨r,g⟩ := w
  have aux : ∀n : Nat,∀i : Int,i-r≤↑n → Hit x i → ∃j,Last x j := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro i u a
      by_cases t : ∃j,Hit x j ∧ j<i
      · obtain ⟨j,b,l⟩ := t
        have := g j b
        exact ih (j-r).toNat (by omega) j (by omega) b
      exact ⟨i,a,fun j b => by by_cases l : j<i;exact False.elim (t ⟨j,b,l⟩);omega⟩
  obtain ⟨i,a⟩ := visit p (show 0<1 by decide)
  exact aux (i-r).toNat i (by omega) ⟨_,by decide,a⟩

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop
