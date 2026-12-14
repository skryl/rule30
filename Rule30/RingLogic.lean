import Rule30.RingReload

/-!
Each logic operand is one earlier output. Replacing just that bit at
the first sample gives the other execution at the second sample,
with no changes to any companion sites.
-/
namespace Rule30.RingScan.Add

def logic (m x : Tape) : Program := fun i => gate (m i) (x i)

variable {m x : Tape} {n k : Nat} {c : Bool}

theorem nor (x : Tape) (n : Nat) :
    carry (logic white x) true n=true ↔ ∀ k<n,x k=false := by
  induction n with
  | zero => exact ⟨fun _ _ h => by omega,fun _ => rfl⟩
  | succ n ih =>
    rw [carry,show logic white x n=gate true (x n) by rfl,(mask _ _).2,
      Bool.and_eq_true,Bool.not_eq_true',ih]
    constructor
    · intro h k hk
      by_cases e : k=n
      · subst k;exact h.2
      exact h.1 k (by omega)
    exact fun h => ⟨fun k hk => h k (by omega),h n (by omega)⟩

theorem single_edit (m x : Tape) (b : Bool) (h : k<n) (c : Bool) :
    seed (logic m (replace x k b)) n c=replace (seed (logic m x) n c) (mark k) b := by
  funext i
  by_cases e : i=mark k
  · subst i
    rw [replace,if_pos rfl,(literal h).2.1]
    simp [logic,gate,replace]
  rw [replace,if_neg e]
  cases i with
  | zero => rfl
  | succ i =>
    rw [seed,seed]
    by_cases z : i<6*n
    · rw [if_pos z,if_pos z]
      by_cases a : i/6=k
      · have q : i%6≠2 := by unfold mark index at e;omega
        have g : i%6=0 ∨ i%6=1 ∨ i%6=3 ∨ i%6=4 ∨ i%6=5 := by omega
        rcases g with g|g|g|g|g <;> rw [g] <;> rfl
      simp only [logic,replace,if_neg a]
    rw [if_neg z,if_neg z]

theorem feedback (m x : Tape) (b : Bool) (h : k<n) (c : Bool) (i : Nat)
    (hi : i<capacity (endPos n) 1) :
    atTime (replace (record (logic m x) n c 1) (mark k) b)
      (moment n 2-moment n 1) i=record (logic m (replace x k b)) n c 2 i := by
  have a := transition (replace (record (logic m x) n c 1) (mark k) b) (endPos n) 1 i hi
  refine a.trans ?_
  have z := rising (endPos n) 1
  rw [retimed _ _ _ 1 _ (by omega),single_edit _ _ _ h]
  apply same_prefix _ i hi
  intro l hl
  rw [passes,replace,replace,retimed _ _ _ 0 _ hl]
  rfl

theorem computed_nor (x : Tape) (n : Nat) :
    record (logic white x) n true 2 (mark n)=true ↔ ∀ k<n,x k=false := by
  rw [retimed _ _ _ 1 _ (room _ _ _ (by unfold mark endPos;omega))]
  exact (congrArg (·=true) (final_bit _ _ _)).to_iff.trans (nor x n)

theorem selected (h : k<n) :
    atTime (replace (record (logic white dark) n true 1) (mark k) true)
      (moment n 2-moment n 1) (mark n)=false := by
  rw [feedback _ _ _ h _ _ (room _ 0 _ (by unfold mark endPos;omega))]
  apply Bool.eq_false_iff.mpr
  intro z
  have q := (computed_nor _ _).mp z k h
  simp [replace] at q

end Rule30.RingScan.Add
