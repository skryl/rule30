import Rule30.QuickStopFreeSpanDepth

/-! The backwards problem only asks for a first successful operand and waiting predecessors. -/
namespace Rule30.Quick.Stop.Free.Port.Span

variable {x y z : Row} {n m t i j k : Nat}

def History (f : Nat → Row) :=
  (∀k,Primed (f k)) ∧ delay (f 0)=2 ∧
  ∀k,delay (f (k+1))=0 ∧ run (f (k+1)) 11=f k

theorem Fast.previous (h : Fast x k) (a : Primed y) (d : delay y=0)
    (e : run y 11=x) : Fast y (k+1) := by
  have u (j : Nat) : choice y (j+1)=choice x j := by
    rw [choice,choice,Nat.add_comm j,Nat.mul_add,run_add, Nat.mul_one,e]
  refine ⟨a,⟨?_,?_⟩,by rw [u,h.2.2]⟩
  · rw [issued,u,h.2.2];decide
  intro j l
  cases j with
  | zero => exact decide_eq_false (fun q => q d)
  | succ j =>
    rw [issued,u]
    exact h.2.1.2 j (by omega)

variable {f : Nat → Row}

theorem History.fast (h : History f) (k : Nat) : Fast (f k) k := by
  induction k with
  | zero =>
    refine ⟨h.1 0,⟨?_,by intro j l;omega⟩,h.2.1⟩
    change decide (delay (f 0)≠0)=true
    rw [h.2.1];decide
  | succ k ih => exact ih.previous (h.1 _) (h.2.2 k).1 (h.2.2 k).2


noncomputable def reverse (h : Deep x 0) : (k : Nat) → {z : Row // Deep z k}
  | 0 => ⟨x,h⟩
  | k+1 => ⟨Classical.choose (reverse h k).2.back,
    (Classical.choose_spec (reverse h k).2.back).1⟩

theorem backwards (h : Deep x 0) : History (fun k => (reverse h k).val) := by
  refine ⟨fun k => (reverse h k).2.fast.1,h.fast.2.2,fun k => ⟨?_,?_⟩⟩
  · have e := (reverse h (k+1)).2.fast.2.1.2 0 (by omega)
    rw [issued,decide_eq_false_iff_not] at e
    exact Classical.byContradiction e
  dsimp only
  rw [reverse]
  exact (Classical.choose_spec (reverse h k).2.back).2

theorem history_iff : Unlimited ↔ ∃f,History f := by
  constructor
  · intro h
    obtain ⟨x,g⟩ := deep_iff.mp h
    exact ⟨_,backwards g⟩
  rintro ⟨f,g⟩ k
  exact ⟨_,g.fast k⟩


theorem History.move (h : History f) (k j : Nat) :
    run (f (k+j)) (11*j)=f k := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ,Nat.add_comm (11*j),run_add,←Nat.add_assoc,(h.2.2 (k+j)).2,ih]

theorem History.distinct (h : History f) (l : j<k) :
    ¬Prefix (f j) (f k) (radius j) := by
  intro p
  have v := (h.fast j).retain (h.1 k) p (Nat.le_refl _)
  exact Bool.false_ne_true (((h.fast k).2.1.2 j l).symm.trans v.2.1.1)

theorem History.finite (h : History f) (k : Nat) :
    Map.Loss (code.row (take (f k) (radius k))) (due k) :=
  ((h.fast k).retain (ready _) (copy (h.1 k) _) (Nat.le_refl _)).loss

end Rule30.Quick.Stop.Free.Port.Span
