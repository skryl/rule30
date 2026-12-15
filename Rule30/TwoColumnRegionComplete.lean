import Rule30.TwoColumnRegionRank

/-! Completeness relative to the class of rank certificates.
An active component cannot be inside a closed region. The other
five syntactic conditions are inherited on deleting instructions. -/
namespace Rule30.Two.Column.Path.Region.Graph
open Reach
open Ray (Table Label State)
variable {m : Nat} {p : Table m} {s : State m} {q i j k : Label m} {n : Nat}
open Route (swapped)
variable {u v : Table m} {r : Rank m}

def Part (u v : Table m) := ∀ q, u q=.halt ∨ u q=v q

theorem Part.flip (l : Part u v) : Part (swapped u) (swapped v) := by
  intro q
  rcases l q with e|e <;> simp [swapped,e]

theorem Part.running (l : Part u v) (e : u q≠.halt) : u q=v q := (l q).resolve_left e

theorem Part.halt (l : Part u v) (e : v q=.halt) : u q=.halt :=
  (l q).elim id (fun h => h.trans e)

theorem Part.single (l : Part u v) (z : Transfer.single v) : Transfer.single u := by
  intro i a j b x s y t
  exact z _ _ _ _ ((l.running (by simp [x])).symm.trans x)
    (fun h => s (l.halt h)) ((l.running (by simp [y])).symm.trans y)
    (fun h => t (l.halt h))

theorem Part.terminal (l : Part u v) (z : Blind.terminal v) : Blind.terminal u := by
  intro i j e
  exact l.halt (z i j ((l.running (by simp [e])).symm.trans e))

theorem Part.blind (l : Part u v) (z : Blind.blind v) : Blind.blind u := by
  intro i j t e
  exact (z i j t ((l.running (by simp [e])).symm.trans e)).imp_right (Or.imp l.halt l.halt)

theorem Part.transfer (l : Part u v) (z : simple v) (h : ¬closed v) : simple u := by
  rcases z with a|a|a|a|a|a
  · exact False.elim (h a)
  · exact Or.inr (Or.inl ⟨l.single a.1,l.flip.single a.2⟩)
  · exact Or.inr (Or.inr (Or.inl (l.terminal a)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (l.flip.terminal a))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (l.blind a)))))
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (l.flip.blind a)))))

theorem lower (a : ordered p r) (g : Visits p i j) : r j≤r i := by
  induction g with
  | here => exact Nat.le_refl _
  | go _ e ih =>
    rcases e with rfl|rfl
    · exact Nat.le_trans (a ⟨_,0,0⟩) ih
    exact Nat.le_trans (a ⟨_,1,1⟩) ih

theorem subtable (a : ordered p r) (g : active p i=true) :
    Part (restrict p (rank p) (rank p i)) (restrict p r (r i)) := by
  intro j
  by_cases u : rank p j=rank p i
  · have w := component (reflects.mp u) g
    have t := Nat.le_antisymm (lower a w.2) (lower a w.1)
    exact Or.inr (by simp [restrict,u,t])
  exact Or.inl (by simp [restrict,u])

theorem escape (r : Rank m) (g : active p i=true) : ¬closed (restrict p r (r i)) := by
  intro c
  obtain ⟨a,j,b,d⟩ := live.mp g
  have w {k : Label m} (u : Visits p i k) : restrict p r (r i) k≠.halt := by
    induction u with
    | here => simpa [restrict] using a
    | @go s t _ e ih =>
      have l : r s=r i := left (s:=⟨s,0,0⟩) ih
      rcases e with rfl|rfl
      · have h := c ⟨s,0,0⟩ ih
        rw [inside l] at h;exact h
      have h := c ⟨s,1,1⟩ ih
      rw [inside l] at h;exact h
  exact w b (by simp [restrict,d])

theorem refinePlan (o : Plan p r) : Plan p (rank p) := by
  refine ⟨decreasing p,fun i => ?_⟩
  by_cases h : active p i=true
  · exact (subtable o.order h).transfer (o.region i) (escape r h)
  exact Or.inl (zero h)

def solve (p : Table m) := check p (rank p)

theorem exact_test : solve p=true ↔ ∃ r, Plan p r :=
  ⟨fun h => ⟨_,verified.mp h⟩,fun ⟨_,v⟩ => verified.mpr (refinePlan v)⟩

theorem simulation (v : solve p=true) (s : State m) :
    (Sheet.simulation p).Rel s (row p (rank p) (fun _ => false) s (Path.capacity s)) :=
  accepted v (fits s) _

end Rule30.Two.Column.Path.Region.Graph
