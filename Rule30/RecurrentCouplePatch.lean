import Rule30.RecurrentCoupleBoard

/-!
An arbitrary set of stored bits can be changed at one checkpoint.
The comparison has exactly those physical changes and no others.
Its next live operation still uses the most recent pair.
-/
namespace Rule30.Recurrent.Couple

def changeAt (x : Row) (i : Nat) (e : Pair) := mark x (location i) e

theorem off (x : Row) (j i : Int) (e : Pair) (a : i ≠ j) (b : i ≠ j+1) :
    mark x j e i = x i := by
  obtain ⟨u,v⟩ := e
  cases u <;> cases v <;> simp [mark,Dual.mark,toggle,a,b]

theorem here (x : Row) (i : Nat) (e : Pair) :
    localRow (changeAt x i e) i = mark (localRow x i) (slot (route i)) e := by
  have f := move x (-(base sparse i)) (slot (route i)) e
  simp only [Int.add_neg_eq_sub] at f
  exact f.symm

theorem there (x : Row) {i j : Nat} (ne : j ≠ i) (e : Pair) :
    Near (localRow (changeAt x i e) j) (localRow x j) := by
  intro z lo hi
  have a := slot_bounds (route i)
  have d : base sparse i+2400 < base sparse j ∨ base sparse j+2400 < base sparse i := by
    rcases Nat.lt_or_gt_of_ne ne with lt|gt
    · exact Or.inr (apart lt)
    · exact Or.inl (apart gt)
  unfold localRow zoom changeAt
  exact off _ _ _ _ (by unfold location;omega) (by unfold location;omega)

theorem earlier (x : Row) {i j : Nat} (lt : i < j) (e : Pair) :
    ∀ k ≤ (400:Int), localRow (changeAt x i e) j k = localRow x j k := by
  intro k hi
  have a := slot_bounds (route i)
  have d := apart lt
  unfold localRow zoom changeAt
  exact outside _ _ _ _ (by unfold location;omega)

variable {x : Row} {n : Nat}

theorem Archive.change (a : Archive x n) (i : Nat) (le : i ≤ n) (e : Pair) :
    Archive (changeAt x i e) n := by
  constructor
  · intro j hi
    have q := slot_bounds (route i)
    have : location i ≤ 69 := by unfold location base;omega
    rw [changeAt,off _ _ _ _ (by omega) (by omega),a.blank j hi]
  · rcases Nat.lt_or_eq_of_le le with lt|eq
    · obtain ⟨z,r,h⟩ := a.active
      exact ⟨_,r,fun j hj => (earlier x lt e j hj).trans (h j hj)⟩
    · subst i; rw [here];exact a.active.marked e
  · intro j lj
    by_cases eq : j=i
    · subst j;rw [here];exact (a.old _ le).marked e
    · obtain ⟨z,r,h⟩ := a.old j lj
      exact ⟨_,r,fun k l u => (there x eq e k l u).trans (h k l u)⟩

theorem record_change (x : Row) (i j : Nat) (e : Pair) :
    record (changeAt x i e) j =
      if j=i then both (record x i) e else record x j := by
  by_cases eq : j=i
  · subst j
    rw [if_pos rfl,record,here,stored,sample]
    rfl
  · rw [if_neg eq]
    exact (there x eq e).stored _

abbrev Masks := Nat → Pair

def patch (x : Row) (e : Masks) : Nat → Row
  | 0 => x
  | k+1 => changeAt (patch x e k) k (e k)

theorem Archive.patch_ok (a : Archive x n) (e : Masks) (k : Nat) (le : k ≤ n+1) :
    Archive (patch x e k) n := by
  induction k with
  | zero => exact a
  | succ k ih => exact (ih (by omega)).change k (by omega) _

theorem read_patch (x : Row) (e : Masks) (k i : Nat) :
    record (patch x e k) i = if i < k then both (record x i) (e i) else record x i := by
  induction k with
  | zero => rw [patch,if_neg (by omega)]
  | succ k ih =>
    rw [patch,record_change]
    by_cases q : i=k
    · subst k;rw [if_pos rfl,ih,if_neg (by omega),if_pos (by omega)]
    · rw [if_neg q,ih]
      simp [show i < k+1 ↔ i < k by omega]

theorem only (x : Row) (e : Masks) (k : Nat) (j : Int)
    (away : ∀ i < k, j ≠ location i ∧ j ≠ location i+1) :
    patch x e k j = x j := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have eq := away k (by omega)
    rw [patch,changeAt,off _ _ _ _ eq.1 eq.2]
    exact ih (fun i lo => away i (by omega))

def replace (x : Row) (n : Nat) (d : Nat → Pair) :=
  patch x (fun i => both (record x i) (d i)) (n+1)

theorem Archive.replaced (a : Archive x n) (d : Nat → Pair) :
    Archive (replace x n d) n := a.patch_ok _ _ (Nat.le_refl _)

theorem read_replace (x : Row) (n i : Nat) (le : i ≤ n) (d : Nat → Pair) :
    record (replace x n d) i = d i := by
  rw [replace,read_patch,if_pos (by omega)]
  simp [both]

end Rule30.Recurrent.Couple
