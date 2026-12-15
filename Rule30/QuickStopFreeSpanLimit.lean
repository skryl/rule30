import Rule30.QuickStopFreeSpanTree

/-! Arbitrarily late successful tests are equivalent to a sensitive waiting orbit. -/
namespace Rule30.Quick.Stop.Free.Port.Span

variable {x y z : Row} {n m t i j k : Nat}

theorem quiet (h : ∀n,Rich x n) :
    Primed x ∧ ∀j,issued x j=false := by
  obtain ⟨_,_,_,f,p⟩ := h 0 0
  have a := p.symm.prime f.1
  refine ⟨a,fun j => Bool.eq_false_iff.mpr ?_⟩
  intro e
  obtain ⟨k,g⟩ := earliest (p:=issued x) ⟨j,e⟩
  obtain ⟨y,i,l,b,q⟩ := h (Lead.date x k) (Lead.date x k)
  have w := (Lead.word a g).1.1
  have u := b.warning.2 (Lead.date x k) (by unfold radius;omega)
  rw [q.warning (Nat.le_refl _),u] at w
  contradiction

theorem boundary_of_rich (h : ∀n,Rich x n) : Boundary x := by
  refine ⟨(quiet h).1,(quiet h).2,?_⟩
  intro n
  obtain ⟨y,k,_,b,q⟩ := h n n
  have l := copy b.1 (max n (radius k))
  exact ⟨_,_,q.trans (l.trim (Nat.le_max_left _ _)),
    b.retain (ready _) l (Nat.le_max_right _ _)⟩

theorem Boundary.late (b : Boundary x) (k : Nat) (p : Prefix x y n)
    (f : Fast y k) : n<radius k := by
  apply Nat.lt_of_not_ge
  intro e
  exact Bool.false_ne_true ((b.2.1 k).symm.trans (f.retain b.1 p.symm e).2.1.1)

theorem Boundary.rich (b : Boundary x) (n : Nat) : Rich x n := by
  intro j
  obtain ⟨w,k,p,f⟩ := b.2.2 (n+radius j)
  have l := b.late k p f
  exact ⟨_,_,by unfold radius at l;omega,f,p.trim (by omega)⟩

theorem Boundary.every (b : Boundary x) : Unlimited := by
  intro k
  obtain ⟨y,j,l,f,_⟩ := b.rich 0 k
  exact ⟨_,f.advance l⟩

theorem equivalent : Unlimited ↔ ∃x,Boundary x := by
  refine ⟨fun h => ?_,fun ⟨_,b⟩ => b.every⟩
  have a : Rich master 0 := by
    intro m
    obtain ⟨y,p⟩ := h m
    exact ⟨_,_,Nat.le_refl _,p,common last.1 p.1⟩
  exact ⟨_,boundary_of_rich (richness a)⟩

end Rule30.Quick.Stop.Free.Port.Span
