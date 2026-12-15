import Rule30.HiddenTileIvyAlternate

/-! At every positive turn the observed bit itself is one.
The second physical register controls whether a single change
silences all later reports or only one. -/
namespace Rule30.HiddenTile.Ivy.Alternate
open Willow (Slot older newer)
open Twig (Map Feed state Strike)

variable {x : Row} {k d j : Nat}

theorem occupiedAt (g : Ready x program 1) (k : Nat) : occupied x k ↔ 0<k := by
  rw [g.read,active,high]

theorem contact (g : Ready x program 1) (a : 0<k) :
    Birch.At Spruce.reader (aperture x k) 0 0 [] 0 29 ∧
    Birch.At Spruce.reader (aperture x k) 49 3 [] 98 122 ∧
    run x (194945*k+16075) 1733=true ∧
    run x (194945*k) 16863=decide (k%2=1) := by
  have h := Aligned.contacts g (k:=k) ((occupiedAt g k).mpr a)
  have e := (Aligned.stored g k).2
  rw [machine,Fir.view_run,Fir.view,active,low _ a] at e
  refine ⟨h.1,h.2.1,?_,e⟩
  rw [←(position x k).2]
  exact (Aligned.data g k).trans ((congrArg older (active 0 k)).trans ((high k).mpr a))

theorem reports (g : Ready x program 1) (t : Nat) :
    fires (run x) 0 t ↔ ∃u,t=anchor u+18 ∧ 0<u := by
  simp only [g.fires,occupiedAt g]

theorem changed (g : Ready x program 1) (a : 0<k) (v : Strike d j) (t : Nat) :
    fires (veto x k d j) 0 t ↔
      ∃u,t=anchor u+18 ∧ (0<u ∧ u<k ∨ k<u ∧ k%2=1) := by
  rw [g.changed ((occupiedAt g k).mpr a) v]
  apply exists_congr
  intro u
  rw [revised _ _ _ a]
  by_cases e : u<k
  · rw [if_pos e,high]
    omega
  rw [if_neg e]
  split
  · rw [high]
    omega
  rw [show older 0=false by rfl]
  simp
  omega

theorem rearm (g : Ready x program 1) (a : 0<k) (v : Strike d j) (u : Nat) :
    fires (veto x k d j) 0 (anchor (k+1+u)+18) ↔ run x (194945*k) 16863=true := by
  rw [changed g a v,(contact g a).2.2.2,decide_eq_true_eq]
  constructor
  · rintro ⟨j,h,c⟩
    unfold anchor period at h
    omega
  exact fun h => ⟨_,rfl,Or.inr ⟨by omega,h⟩⟩

end Rule30.HiddenTile.Ivy.Alternate
