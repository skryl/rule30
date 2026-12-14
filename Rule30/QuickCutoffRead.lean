import Rule30.QuickCutoff

/-!
The cutoff preserves all transfer indices through the chosen horizon.
A stationary pattern that sees phase zero can be used directly on
the capped row, with no extra cells in the pattern.
-/
namespace Rule30.Quick.Return.Cutoff

variable {x : Nat}

def Guarded (d : Detector) :=
  -6≤d.start ∧ ∀ u : Row, d.fires u → phase u=true

theorem Guarded.fires {d : Detector} (g : Guarded d) (h : Safe x) (limit t : Nat) :
    d.fires (run (capped limit x) t) ↔ t≤limit ∧ d.fires (run (start x) t) := by
  have p := g.1
  constructor
  · intro f
    have a : t≤limit := by
      apply Nat.le_of_not_gt
      intro u
      have r := g.2 _ f
      rw [quiet h _ _ u] at r
      contradiction
    exact ⟨a,fun i => (keep h _ _ a _ (by omega)).symm.trans (f i)⟩
  rintro ⟨a,f⟩
  exact fun i => (keep h _ _ a _ (by omega)).trans (f i)

theorem Guarded.eventually {d : Detector} (g : Guarded d) (h : Safe x) (limit : Nat) :
    d.eventually (capped limit x) ↔ ∃ t≤limit, d.fires (run (start x) t) := by
  constructor
  · rintro ⟨t,p⟩
    exact ⟨t,(g.fires h _ _).mp p⟩
  rintro ⟨t,a,p⟩
  exact ⟨t,(g.fires h _ _).mpr ⟨a,p⟩⟩

theorem Guarded.first {d : Detector} (g : Guarded d) (h : Safe x) {limit t : Nat}
    (a : t≤limit) (p : d.fires (run (start x) t))
    (q : ∀ i<t, ¬d.fires (run (start x) i)) :
    d.fires (run (capped limit x) t) ∧ ∀ i<t, ¬d.fires (run (capped limit x) i) :=
  ⟨(g.fires h _ _).mpr ⟨a,p⟩,fun i hi f => q i hi ((g.fires h _ _).mp f).2⟩

theorem Guarded.unique {d : Detector} (g : Guarded d) (h : Safe x) {limit t : Nat}
    (a : t≤limit) (p : ∀ i≤limit, d.fires (run (start x) i) ↔ i=t) (i : Nat) :
    d.fires (run (capped limit x) i) ↔ i=t := by
  rw [g.fires h]
  exact ⟨fun u => (p i u.1).mp u.2,fun e => e.symm ▸ And.intro a ((p t a).mpr rfl)⟩

theorem seen_eq (h : Safe x) (limit t : Nat) :
    seen (run (capped limit x) t)=if t≤limit then seen (run (start x) t) else false := by
  split
  · rename_i ht
    unfold seen phase
    simp only [keep h limit t ht (-6) (by decide),keep h limit t ht (-5) (by decide),
      keep h limit t ht (-4) (by decide),keep h limit t ht (-3) (by decide),
      keep h limit t ht (-2) (by decide),keep h limit t ht (-1) (by decide),
      keep h limit t ht 0 (by decide),keep h limit t ht 1 (by decide),
      keep h limit t ht 2 (by decide),keep h limit t ht 3 (by decide),
      keep h limit t ht 4 (by decide),keep h limit t ht 5 (by decide)]
  rw [seen,quiet h _ _ (by omega)]
  rfl

theorem counted (h : Safe x) (limit t : Nat) (ht : t≤limit+1) :
    count (capped limit x) t=count (start x) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [count,count,ih (by omega),seen_eq h,if_pos (by omega)]

theorem freezes (h : Safe x) (limit t : Nat) (ht : limit<t) :
    count (capped limit x) t=count (start x) (limit+1) := by
  obtain ⟨k,rfl⟩ : ∃ k : Nat,t=limit+1+k := ⟨t-(limit+1),by omega⟩
  rw [count_add,counted h _ _ (by omega)]
  have e : count (run (capped limit x) (limit+1)) k=0 := by
    apply count_zero
    intro i _
    rw [←run_add,seen_eq h,if_neg (by omega)]
  omega

def Sample (u : Row) (n t : Nat) (b : Bool) :=
  count u t=n ∧ seen (run u t)=true ∧ run u t 4=b

theorem sample (h : Safe x) {limit t n : Nat} {b : Bool} (a : t≤limit)
    (r : Shows (start x) n t b) : Sample (capped limit x) n t b := by
  rw [Sample,counted h _ _ (by omega),seen_eq h,if_pos a,keep h _ _ a _ (by decide)]
  exact ⟨r.1,r.2.1,r.2.2.1⟩

theorem copies (h : Safe x) {limit t n : Nat} {b : Bool} (a : t+8≤limit)
    (r : Shows (start x) n t b) :
    let u := capped limit x
    Sample u n t b ∧ run u (t+4) 2=b ∧ run u (t+8) 1=b ∧ run u (t+8) 2=b := by
  refine ⟨sample h (by omega) r,?_⟩
  rw [keep h _ _ (by omega) _ (by decide),keep h _ _ a _ (by decide),
    keep h _ _ a _ (by decide)]
  exact r.cells

end Rule30.Quick.Return.Cutoff
