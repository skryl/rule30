import Rule30.HiddenTileIvyGapWait

/-! A second test distinguishes exhaustion from a renewable
marked launch. Every sample is compared at one traversal lag. -/
namespace Rule30.HiddenTile.Ivy.Gap
open Literal (Mounted Starts)
open Willow (Slot older)
open Fifo (line loss First)

variable {x : Row} {n k t : Nat} {c b : Bool}

theorem Loaded.compare (g : Loaded x n c b) (t : Nat) :
    loss (run x) (span n) t ↔
      differs (slot n c b (t/period+span n)) (slot n c b (t/period)) (t%period) := by
  have e := (Starts.scheduled g).compare (repeats n c) (trace x)
    (t/period) (t%period) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod] at e
  exact e

theorem Loaded.renew (g : Loaded x n true true) :
    Cyclic (run x) 0 (period*span n) := by
  intro t _
  apply Decidable.byContradiction
  change ¬loss (run x) (span n) t
  rw [g.compare,Gap.returning,Gap.returning]
  simp [current,phase,Nat.add_mod_right,differs]

theorem Loaded.finite (g : Loaded x n false true) :
    First (run x) (span n) 24483 := by
  have q (t : Nat) (a : t<period) :
      loss (run x) (span n) t ↔ Fifo.offset t := by
    rw [g.compare,Nat.div_eq_of_lt a,Nat.mod_eq_of_lt a,Nat.zero_add,finished,
      if_neg (by omega),fresh,show header true=3 by rfl]
    simp [differs,Fifo.offset,show older 3=true by rfl,show older 0=false by rfl,
      show (3:Slot)≠0 by decide,or_assoc]
  refine ⟨(q _ (by decide)).mpr (Or.inl rfl),?_⟩
  intro t l
  rw [q _ (by unfold period;omega)]
  unfold Fifo.offset
  omega

theorem Loaded.initialZero (g : Loaded x n c false) : First (run x) (span n) 24616 := by
  have q (t : Nat) (a : t<period) : loss (run x) (span n) t ↔ t=24616 := by
    rw [g.compare,Nat.div_eq_of_lt a,Nat.mod_eq_of_lt a,Nat.zero_add,span,Gap.dark,
      fresh,show header false=1 by rfl]
    simp [differs,show older 1=false by rfl,show older 0=false by rfl,show (1:Slot)≠0 by decide]
  refine ⟨(q _ (by decide)).mpr rfl,?_⟩
  intro t l
  rw [q _ (by unfold period;omega)]
  omega

theorem exhausted (n : Nat) (c b : Bool) (k : Nat) :
    line (program n c) [b] k=[] ↔
      (b=false ∧ 0<k) ∨ (b=true ∧ c=false ∧ span n≤k) := by
  rw [←(source n c b k).2,(source n c b k).1.empty]
  change slot n c b k=0 ↔ _
  cases b with
  | false =>
    cases k with
    | zero => rw [fresh];simp [show header false≠0 by decide]
    | succ k => rw [dark];simp
  | true =>
    have h : current n k≠0 := by
      unfold current
      split
      · decide
      split <;> decide
    cases c with
    | true => simp [returning,h]
    | false =>
      rw [finished]
      split <;> simp [h] <;> omega

theorem Loaded.halts (g : Loaded x n c b) :
    (∃t,loss (run x) (span n) t) ↔ Halts CTS.next CTS.halted (CTS.initial (program n c) [b]) := by
  change _ ↔ ∃k,line (program n c) [b] k=[]
  simp only [exhausted]
  cases b with
  | false =>
    exact iff_of_true ⟨_,g.initialZero.1⟩ ⟨1,Or.inl ⟨rfl,by decide⟩⟩
  | true =>
    cases c with
    | false =>
      exact iff_of_true ⟨_,g.finite.1⟩ ⟨_,Or.inr ⟨rfl,rfl,Nat.le_refl _⟩⟩
    | true =>
      exact iff_of_false (fun ⟨t,v⟩ => v (g.renew t (by omega))) (by simp)

end Rule30.HiddenTile.Ivy.Gap
