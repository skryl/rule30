import Rule30.TransitGaugeAlarm

/-!
The comparison accounts for every permanently low stationary
site, without assuming periodicity or any finiteness of the row.
-/
namespace Rule30.Transit.Gauge

def blank : Row := fun _ => false

theorem off : ¬siren.eventually blank := by
  have same (t : Nat) : run blank t=blank := by
    induction t with
    | zero => rfl
    | succ t ih => rw [run,ih];rfl
  rintro ⟨t,h⟩
  rw [high,same,blank] at h
  contradiction

variable {x y : Row} {n : Nat}

theorem first_change (a : ¬siren.eventually y) (b : Rightmost x y (-↑n)) :
    siren.fires (run x n) ∧ ∀ t<n, ¬siren.fires (run x t) := by
  rw [high]
  have quiet (t : Nat) : run y t 0=false := by
    cases e : run y t 0 with
    | false => rfl
    | true => exact False.elim (a ⟨_,high.mpr e⟩)
  constructor
  · have g := b.after n
    rw [show -(n:Int)+↑n=0 by omega] at g
    have z := g.1
    rw [quiet] at z
    simpa using z
  intro t ht
  rw [high,(b.after t).2 _ (by omega),quiet]
  decide

theorem unique (a : ¬siren.eventually y) (b : ¬siren.eventually x)
    (e : ∀ j>0, x j=y j) : x=y := by
  apply Classical.byContradiction
  intro ne
  obtain ⟨j,h⟩ := exists_rightmost ne e
  have w : j≤0 := Int.le_of_not_gt fun g => h.1 (e j g)
  rw [show j= -↑(-j).toNat by omega] at h
  exact b ⟨_,(first_change a h).1⟩

private theorem nearest {k : Nat} (h : x (1+↑k)=true) : ∃ n, East x n := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases before : ∃ i<k, x (1+↑i)=true
    · obtain ⟨i,lt,e⟩ := before
      exact ih _ lt e
    refine ⟨k,?_⟩
    intro j hj e
    by_cases eq : j=1+↑k
    · rw [eq,h,decide_eq_true rfl]
    rw [decide_eq_false eq]
    cases s : x j with
    | false => rfl
    | true =>
      apply False.elim
      apply before
      exact ⟨(j-1).toNat,by omega,by rwa [show (1:Int)+↑(j-1).toNat=j by omega]⟩

/-- The first one on the right determines the entire left half of
a silent input. With no such one only the empty row is silent. -/
theorem classify (x : Row) :
    ¬siren.eventually x ↔ x=blank ∨ ∃ n, Holds x n n := by
  constructor
  · intro h
    by_cases positive : ∃ k : Nat, x (1+↑k)=true
    · obtain ⟨k,e⟩ := positive
      obtain ⟨n,r⟩ := nearest e
      have good := installed n n x
      have eq : x=seed n n x := by
        apply unique (fun z => good.detects.mp z rfl) h
        intro j hj
        rw [seed,if_neg (by omega)]
        split
        · exact r _ hj (by omega)
        rfl
      exact Or.inr ⟨n,eq.symm ▸ good⟩
    left
    apply unique off h
    intro j hj
    cases e : x j with
    | false => rfl
    | true =>
      exact False.elim (positive ⟨(j-1).toNat,by rwa [show (1:Int)+↑(j-1).toNat=j by omega]⟩)
  rintro (rfl|⟨n,h⟩)
  · exact off
  exact fun z => h.detects.mp z rfl

end Rule30.Transit.Gauge
