import Rule30.TwoColumnRegionCheck

/-! Compute directed reachability of control labels by a bounded
flood. Both DECJZ exits are edges, whether feasible or not. -/
namespace Rule30.Two.Column.Path.Region.Graph
open Reach
open Ray (Table Label State)
variable {m : Nat} {p : Table m} {s : State m} {q i j k : Label m} {n : Nat}

def edge (p : Table m) (i j : Label m) :=
  next p i 0=j ∨ next p i 1=j

instance (p : Table m) (i j : Label m) : Decidable (edge p i j) := by
  unfold edge
  infer_instance

inductive Visits (p : Table m) (q : Label m) : Label m → Prop where
  | here : Visits p q q
  | go {i j} : Visits p q i → edge p i j → Visits p q j

theorem Visits.trans (a : Visits p q i) (b : Visits p i j) : Visits p q j := by
  induction b with
  | here => exact a
  | go _ e ih => exact ih.go e

theorem move (p : Table m) (s : State m) : Visits p s.pc (step p s).pc := by
  apply Visits.here.go
  exact (exits_two p s).imp Eq.symm Eq.symm

theorem allDistinct (m : Nat) : (Paths.labels m).Nodup := by
  apply List.pairwise_iff_getElem.mpr
  intro i j _ _ l
  simp only [Paths.labels,List.getElem_ofFn]
  exact fun h => Nat.ne_of_lt l (congrArg Fin.val h)

def wave (p : Table m) (q : Label m) : Nat → List (Label m)
  | 0 => [q]
  | n+1 =>
    let l := wave p q n
    (Paths.labels m).filter (fun i => l.contains i || l.any (fun j => decide (edge p j i)))

theorem arrived : i∈wave p q (n+1) ↔
    i∈wave p q n ∨ ∃ j∈wave p q n, edge p j i := by
  simp [wave,Pool.label_mem,List.any_eq_true]

theorem unique (p : Table m) (q : Label m) (n : Nat) : (wave p q n).Nodup := by
  cases n with
  | zero => simp [wave]
  | succ n => exact List.Pairwise.filter _ (allDistinct m)

theorem later (a : i∈wave p q n) : i∈wave p q (n+1) := arrived.mpr (Or.inl a)

theorem sound (a : i∈wave p q n) : Visits p q i := by
  induction n generalizing i with
  | zero =>
    simp [wave] at a
    rw [a];exact .here
  | succ n ih =>
    rcases arrived.mp a with g|⟨j,f,e⟩
    · exact ih g
    exact (ih f).go e

theorem strict {a b : List (Label m)} (u : a.Nodup) (l : ∀ t∈a,t∈b)
    (d : i∈b) (v : i∉a) : a.length<b.length :=
  Pool.length_le (List.nodup_cons.mpr ⟨v,u⟩)
    (fun _ g => (List.mem_cons.mp g).elim (fun e => e.symm ▸ d) (l _))

theorem density (p : Table m) (q : Label m) (n : Nat) :
    (∀ i, Visits p q i → i∈wave p q n) ∨ n+1≤(wave p q n).length := by
  induction n with
  | zero => exact Or.inr (by simp [wave])
  | succ n ih =>
    rcases ih with a|a
    · exact Or.inl (fun _ g => later (a _ g))
    by_cases e : ∀ i∈wave p q (n+1),i∈wave p q n
    · left
      intro i g
      induction g with
      | here =>
        apply later
        clear e a
        induction n with
        | zero => simp [wave]
        | succ _ ih => exact later ih
      | go _ l ih => exact arrived.mpr (.inr ⟨_,e _ ih,l⟩)
    right
    apply Classical.byContradiction
    intro f
    apply e
    intro i g
    apply Classical.byContradiction
    intro d
    have := strict (unique p q n) (fun _ => later) g d
    omega

def forward (p : Table m) (q : Label m) := wave p q (m+1)

theorem correct : i∈forward p q ↔ Visits p q i := by
  refine ⟨sound,?_⟩
  rcases density p q (m+1) with e|e
  · exact e i
  have l := Pool.length_le (unique p q (m+1)) (fun t _ => Pool.label_mem t)
  rw [Paths.labels,List.length_ofFn] at l
  omega

end Rule30.Two.Column.Path.Region.Graph
