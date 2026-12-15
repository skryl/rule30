import Rule30.TwoColumnRegionKey

/-! Compress keys into the range of labels. No guessed ranking
or enumeration of possible certificates is needed. -/
namespace Rule30.Two.Column.Path.Region.Graph
open Reach
open Ray (Table Label State)
variable {m : Nat} {p : Table m} {s : State m} {q i j k : Label m} {n : Nat}

def before (p : Table m) (i : Label m) :=
  (Paths.labels m).filter (fun j => decide (key p j<key p i))

theorem earlier : j∈before p i ↔ key p j<key p i := by
  simp [before,Pool.label_mem]

def rank (p : Table m) (i : Label m) := (before p i).length

theorem short (p : Table m) (i : Label m) : rank p i<m+1 := by
  have u : (before p i).Nodup := List.Pairwise.filter _ (allDistinct m)
  have e := strict u (fun j _ => Pool.label_mem j) (Pool.label_mem i)
    (fun g => Nat.lt_irrefl _ (earlier.mp g))
  rwa [Paths.labels,List.length_ofFn] at e

theorem preserves (l : key p i<key p j) : rank p i<rank p j :=
  strict (List.Pairwise.filter _ (allDistinct m))
    (fun _ g => earlier.mpr (Nat.lt_trans (earlier.mp g) l)) (earlier.mpr l)
    (fun g => Nat.lt_irrefl _ (earlier.mp g))

theorem reflects : rank p i=rank p j ↔ key p i=key p j := by
  constructor
  · intro e
    rcases Nat.lt_trichotomy (key p i) (key p j) with l|l|l
    · exact False.elim (Nat.ne_of_lt (preserves l) e)
    · exact l
    exact False.elim (Nat.ne_of_lt (preserves l) e.symm)
  intro e
  simp only [rank,before,e]

theorem decreasing (p : Table m) : ordered p (rank p) := by
  intro c
  rcases Nat.lt_or_eq_of_le (descends (move p c)) with v|v
  · exact Nat.le_of_lt (preserves v)
  exact Nat.le_of_eq (reflects.mpr v)

theorem zero (l : ¬active p i=true) : closed (restrict p (rank p) (rank p i)) := by
  intro c a
  have u := left a
  have g : p c.pc≠.halt := fun e => a (by simp [stopped,restrict,e])
  have v : ¬active p c.pc=true := by
    rw [←on,reflects.mp u,on]
    exact l
  have w := move p c
  have t : p (step p c).pc≠.halt := fun f => v (live.mpr ⟨g,_,w,f⟩)
  have d : ¬active p (step p c).pc=true := fun f => v (back w f)
  have b : rank p (step p c).pc=rank p i := reflects.mpr (by simp [key,d,l])
  rw [inside u]
  simp [stopped,restrict,b,t]

def small (p : Table m) :=
  ∀ (i : Label m), active p i=true → ∀ l : List (Label m), l.Nodup →
    (∀ j∈l, Visits p i j ∧ Visits p j i) → l.length≤5

theorem complete_small (h : small p) : Plan p (rank p) := by
  refine ⟨decreasing p,?_⟩
  intro i
  by_cases v : active p i=true
  · apply five
    intro l d w
    apply h i v l d
    intro j g
    have e : rank p j=rank p i := by
      by_cases b : rank p j=rank p i
      · exact b
      exact False.elim (w j g (by simp [restrict,b]))
    exact (component (reflects.mp e) v).symm
  exact Or.inl (zero v)

theorem automatic (h : small p) (s : State m) :
    (Sheet.simulation p).Rel s (row p (rank p) (fun _ => false) s (Path.capacity s)) :=
  start _ (complete_small h) (fits s)

end Rule30.Two.Column.Path.Region.Graph
