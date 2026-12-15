import Rule30.CompassBellCrestAlignedLayout

/-!
Use the existing physical Ribbon board as an array of one-bit
requests. A second field retains the original word. Its entries
give only ordinary physical pairs. The gate never reads that field.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Aligned
open Pulse (Word)
open Ribbon (slot normal layout direct strip align pairs Clean Fault)

def archive : Word → Word
  | [] => []
  | b::w => b::false::b::archive w

def image : Word → Word → Word
  | [],w => archive w
  | b::u,w => false::b::false::image u w

theorem archived (w : Word) : (archive w).length=3*w.length := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [archive,List.length_cons,List.length_cons,List.length_cons,List.length_cons,ih];omega

theorem size (u w : Word) : (image u w).length=3*(u.length+w.length) := by
  induction u with
  | nil => simp [image,archived]
  | cons b u ih =>
    rw [image,List.length_cons,List.length_cons,List.length_cons,List.length_cons,ih];omega

theorem built (b : Bool) (u w : Word) :
    layout (image (b::u) w)=(b,true)::layout (image u w) := by
  rw [layout,layout,size,size,show ∀ n : Nat,(3*n)%3=0 by intro n;omega,
    show ∀ n : Nat,(3*n)%3=0 by intro n;omega,image,direct,strip]
  rfl

private theorem cleanCons {s : Ribbon.Slots} (h : Clean s) : Clean (normal::s) := by
  rintro (_|i)
  · rfl
  exact h i

private theorem cleanAppend {s t : Ribbon.Slots} (h : Clean s) (e : Clean t) :
    Clean (s++t) := by
  intro i
  rw [slot]
  by_cases g : i<s.length
  · rw [List.getElem?_append_left g];exact h i
  rw [List.getElem?_append_right (by omega)];exact e _

private theorem stored (w : Word) :
    Clean (direct (archive w)) ∧ Clean (pairs (strip (archive w))) := by
  induction w with
  | nil => exact ⟨Ribbon.clean,Ribbon.clean⟩
  | cons b w ih =>
    refine ⟨cleanCons ih.1,?_⟩
    cases b
    · exact ih.2
    exact cleanCons ih.2

theorem unused (w : Word) : Clean (layout (archive w)) := by
  rw [layout,archived,show (3*w.length)%3=0 by omega]
  exact cleanAppend (stored w).1 (stored w).2

theorem assigned (u w : Word) (i : Nat) :
    slot (layout (image u w)) i≠normal ↔ u[i]?=some true := by
  induction u generalizing i with
  | nil => simp [image,unused w i]
  | cons b u ih =>
    rw [built]
    cases i with
    | zero => cases b <;> simp [slot,normal]
    | succ i => exact ih i

def High (u : Word) (i : Nat) := u[i]?=some true ∧ ∀ j<i, u[j]?≠some true

theorem discrepancy (u w : Word) (i : Nat) :
    Fault (layout (image u w)) i ↔ High u i := by
  rw [Fault,High,assigned]
  exact and_congr_right (fun _ => forall_congr' (fun j => forall_congr' (fun _ =>
    (Classical.not_not).symm.trans (not_congr (assigned u w j)))))

theorem clean (u w : Word) :
    Clean (layout (image u w)) ↔ true∉u := by
  constructor
  · intro h e
    obtain ⟨i,l,g⟩ := List.mem_iff_getElem.mp e
    exact (assigned u w i).mpr (List.getElem?_eq_some_iff.mpr ⟨l,g⟩) (h i)
  intro h i
  apply Classical.byContradiction
  intro e
  obtain ⟨l,f⟩ := List.getElem?_eq_some_iff.mp ((assigned u w i).mp e)
  exact h (List.mem_iff_getElem.mpr ⟨i,l,f⟩)

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Aligned
