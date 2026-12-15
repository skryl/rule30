import Rule30.HiddenTileIvyTwin

/-! One initial cell controls an eventual exhaustion, although
both full raw apertures and the observer agree during every
one of the preceding 2n+1 occupied launches. -/
namespace Rule30.HiddenTile.Ivy.Count.Peak
open Literal (Mounted slots)
open Fifo (offset)
open Twig (state Strike)
open Willow (Slot older)

variable {x y : Row} {n k d j : Nat}

theorem smallState (n k : Nat) :
    state (maps (program n)) 0 2 k=if k<2*n+1 then 2 else 0 := by
  have b : allowed 1 2 := Or.inr (Or.inr ⟨rfl,by decide⟩)
  have e := ((profile n).zero b k).symm.trans (smallEnds n k)
  split
  · exact (twoOrZero _ _ _).resolve_right (fun z => by have := e.mp z;omega)
  exact e.mpr (by omega)

theorem literalAlive (g : Mounted x (maps (program n)) 3) (k : Nat) : occupied x k := by
  rw [g.read,constantFull]
  rfl

theorem sameAperture (g : Mounted x (maps (program n)) 3)
    (b : Mounted y (maps (program n)) 2) (l : k<2*n+1) :
    occupied x k ∧ occupied y k ∧ ∀u : Nat,u<232 → aperture x k u=aperture y k u := by
  refine ⟨literalAlive g k,?_,fun _ z => g.compareInput b z ?_⟩
  · rw [b.read,smallState,if_pos l]
    rfl
  rw [constantFull,smallState,if_pos l]
  rfl

theorem exposed (t : Nat) : differs 3 0 t ↔ offset t := by
  simp [differs,offset,or_assoc,show older 3=true by rfl,show older 0=false by rfl,
    show (3:Slot)≠0 by decide]

theorem hidden (t : Nat) : ¬differs 3 2 t := by
  simp [differs,show older 3=true by rfl,show older 2=true by rfl,
    show (2:Slot)≠0 by decide,show (3:Slot)≠0 by decide]

theorem delayed (g : Mounted x (maps (program n)) 3) (b : Mounted y (maps (program n)) 2)
    (t : Nat) :
    run x t 0≠run y t 0 ↔ period*(2*n+1)≤t ∧ offset (t%period) := by
  rw [g.compare b,constantFull,smallState]
  split
  · exact iff_of_false (hidden _) (by unfold period at *;omega)
  rw [exposed]
  exact (and_iff_right (by unfold period at *;omega : period*(2*n+1)≤t)).symm

theorem literalReport (b : Mounted y (maps (program n)) 2) (t : Nat) :
    emptyAt (run y) 0 t ↔ ∃q,t=anchor q+65 ∧ 2*n+1≤q := by
  rw [b.empty]
  apply exists_congr
  intro q
  rw [smallState]
  split
  · simp [show ¬2*n+1≤q by omega,show (2:Slot)≠0 by decide]
  simp [show 2*n+1≤q by omega]

theorem literalClock (g : Mounted x (maps (program n)) 3) :
    Cyclic (run x) 0 (period*(2*n+2)) ∧ ∀t,¬emptyAt (run x) 0 t := by
  obtain ⟨e,z⟩ := installation (program n)
  have h : Loaded (e.row [true,true,true]) (program n) 3 := z _
  have a := h.renew
  simp only [Cyclic,emptyAt,g.same h] at a ⊢
  exact a

end Rule30.HiddenTile.Ivy.Count.Peak
