import Rule30.CompassBellCrestAlignedBase

/-!
The program-only graph depends on the phase immediately after the
initial tape. Starting at the marked vertex, admit all predecessors
one layer at a time. The set grows strictly until it stabilizes.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Aligned
open Plan (Target)

variable (p : Target) (r : p.Phase)

def route : Nat → p.Phase → Bool
  | 0, i => i==p.mark
  | j+1, i => (i==p.mark) || (children p r i).any (route j)

def vertices (k : Nat) := (List.finRange p.prog.size).filter (route p r k)

theorem origin (k : Nat) : route p r k p.mark=true := by
  cases k <;> simp [route]

theorem grows (k : Nat) (i : p.Phase) (h : route p r k i=true) :
    route p r (k+1) i=true := by
  induction k generalizing i with
  | zero =>
    rw [route,Bool.or_eq_true]
    exact Or.inl h
  | succ k ih =>
    rw [route,Bool.or_eq_true] at h ⊢
    rcases h with h|h
    · exact Or.inl h
    obtain ⟨j,e,g⟩ := List.any_eq_true.mp h
    exact Or.inr (List.any_eq_true.mpr ⟨j,e,ih j g⟩)

theorem persists {j k : Nat} (l : j≤k) (i : p.Phase) (h : route p r j i=true) :
    route p r k i=true := by
  induction k with
  | zero => rw [show j=0 by omega] at h;exact h
  | succ k ih =>
    by_cases e : j=k+1
    · rwa [←e]
    exact grows p r k i (ih (by omega))

theorem member (k : Nat) (i : p.Phase) : i∈vertices p r k ↔ route p r k i=true := by
  have e : i∈List.finRange p.prog.size :=
    List.mem_iff_getElem.mpr ⟨i.val,by simp,by simp⟩
  rw [vertices,List.mem_filter,and_iff_right e]

theorem nested (k : Nat) : (vertices p r k).Sublist (vertices p r (k+1)) := by
  unfold vertices
  generalize List.finRange p.prog.size=l
  induction l with
  | nil => exact List.Sublist.refl _
  | cons x l ih =>
    rw [List.filter_cons,List.filter_cons]
    by_cases h : route p r k x=true
    · rw [if_pos h,if_pos (grows p r k x h)]
      exact ih.cons₂ x
    rw [if_neg h]
    split
    · exact ih.cons x
    exact ih

theorem strict (k : Nat) (h : route p r k≠route p r (k+1)) :
    (vertices p r k).length<(vertices p r (k+1)).length := by
  have f := nested p r k
  rcases Nat.lt_or_eq_of_le f.length_le with d|d
  · exact d
  exfalso
  apply h
  funext i
  rw [Bool.eq_iff_iff,←member,←member,f.eq_of_length d]

theorem fixed : ∃ k<p.prog.size, route p r k=route p r (k+1) := by
  apply Classical.byContradiction
  intro e
  have h (k : Nat) (l : k≤p.prog.size) : k<(vertices p r k).length := by
    induction k with
    | zero =>
      have v := (member p r 0 p.mark).mpr (origin p r 0)
      exact List.length_pos_of_mem v
    | succ k ih =>
      have a := strict p r k (fun g => e ⟨k,by omega,g⟩)
      specialize ih (by omega)
      omega
  have a := h _ (Nat.le_refl _)
  have b : (vertices p r p.prog.size).length≤p.prog.size :=
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq List.length_finRange)
  omega

theorem stable {k : Nat} (h : route p r k=route p r (k+1)) (j : Nat) (l : k≤j) :
    route p r j=route p r k := by
  induction j with
  | zero => rw [show k=0 by omega]
  | succ j ih =>
    by_cases e : k=j+1
    · rw [e]
    funext i
    conv => rhs;rw [h]
    rw [route,route,ih (by omega)]

theorem bound (d : Nat) (i : p.Phase) (h : route p r d i=true) :
    route p r (p.prog.size-1) i=true := by
  obtain ⟨k,l,e⟩ := fixed p r
  by_cases f : d<k
  · exact persists p r (by omega) _ h
  rw [stable p r e d (by omega)] at h
  exact persists p r (by omega) _ h

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Aligned
