import Rule30.CompassBellCrestPotentialMap

/-!
Finite predecessor layers for a directed graph with marked vertices.
The list of vertices need only cover the type. The size bound
uses its length.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Potential

structure Graph (V : Type) where
  vertices : List V
  member : ∀ z, z∈vertices
  goal : V → Bool
  children : V → List V
  marked : ∃ z,goal z=true

namespace Graph
variable {V : Type} [DecidableEq V] (a : Graph V)

def gate (u : List (V)) (z : V) :=
  a.goal z || (a.children z).any (fun t => u.contains t)

def layer : Nat → List (V)
  | 0 => a.vertices.filter (fun z => a.goal z)
  | d+1 =>
    let u := layer d
    a.vertices.filter (a.gate u)

def route (d : Nat) (z : V) := (a.layer d).contains z

theorem initial (z : V) : a.route 0 z=true ↔ a.goal z=true := by
  rw [route,List.contains_iff_mem,layer,List.mem_filter,and_iff_right (a.member z)]

theorem next (d : Nat) (z : V) :
    a.route (d+1) z=true ↔ a.goal z=true ∨ ∃ t∈a.children z,a.route d t=true := by
  rw [route,List.contains_iff_mem,layer,List.mem_filter,and_iff_right (a.member z)]
  simp only [gate,Bool.or_eq_true,List.any_eq_true,route]

theorem grows (d : Nat) (z : V) (h : a.route d z=true) : a.route (d+1) z=true := by
  induction d generalizing z with
  | zero => exact (a.next ..).mpr (.inl ((a.initial z).mp h))
  | succ d ih =>
    rw [a.next] at h ⊢
    rcases h with h|⟨t,l,g⟩
    · exact .inl h
    exact .inr ⟨_,l,ih t g⟩

private theorem filtered {α : Type} (f g : α → Bool) (l : List α)
    (h : ∀ x, f x=true → g x=true) : (l.filter f).Sublist (l.filter g) := by
  induction l with
  | nil => exact List.Sublist.refl _
  | cons b l ih =>
    rw [List.filter_cons,List.filter_cons]
    by_cases e : f b=true
    · rw [if_pos e,if_pos (h b e)]
      exact ih.cons₂ b
    rw [if_neg e]
    split
    · exact ih.cons b
    exact ih

theorem nested (d : Nat) : (a.layer d).Sublist (a.layer (d+1)) := by
  cases d with
  | zero =>
    rw [layer,layer]
    apply filtered
    intro z h
    simp [gate,h]
  | succ d =>
    rw [layer,layer]
    apply filtered
    intro z h
    rw [gate,Bool.or_eq_true,List.any_eq_true] at h ⊢
    rcases h with h|⟨t,l,g⟩
    · exact .inl h
    exact .inr ⟨_,l,a.grows _ t g⟩

end Graph
end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Potential
