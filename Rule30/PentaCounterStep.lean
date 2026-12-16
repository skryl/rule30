import Rule30.PentaCounterBroadcast

/-! A local instruction takes one cycle, and either exit of a
conditional decrement takes two. A halt erases the whole tape in
one cycle. The intermediate tape always contains the final answer. -/
namespace Rule30.Penta.Counter
set_option Elab.async false
variable {Q : Type} {p : Program Q} {s : Two.Config Q}

def Instruction (p : Program Q) (s : Two.Config Q) : Prop :=
  let a := input s
  let b := input (Two.step p s)
  Cycle (controller p) a b ∨
    ∃ v, v ≠ [] ∧ Cycle (controller p) a v ∧ Cycle (controller p) v b

theorem instruction (h : ¬ Two.stopped p s) : Instruction p s := by
  obtain ⟨i,m,n⟩ := s
  change p i ≠ .halt at h
  unfold Instruction Two.step
  dsimp only
  cases e : p i with
  | halt => exact False.elim (h e)
  | incX j => exact .inl (incX e m n)
  | incY j => exact .inl (incY e m n)
  | decX j k =>
    refine .inr ⟨_,stage_ne _ _ _ _,testX e m n,?_⟩
    have a := broadcastX (p:=p) (i:=i) (by rw [e];rfl) m n
    by_cases g : m=0 <;> simp [next,e,dest,zero,g] at a ⊢ <;> exact a
  | decY j k =>
    refine .inr ⟨_,stage_ne _ _ _ _,testY e m n,?_⟩
    have a := broadcastY (p:=p) (i:=i) (by rw [e];rfl) m n
    by_cases g : n=0 <;> simp [next,e,dest,zero,g] at a ⊢ <;> exact a

theorem advance (h : ¬Two.stopped p s) :
    Reaches (controller p) (input s) (input (Two.step p s)) := by
  rcases instruction h with a|⟨_,_,a,b⟩
  · exact Reaches.one a
  exact .step a (Reaches.one b)

theorem finish (h : Two.stopped p s) : Cycle (controller p) (input s) [] :=
  stopped h s.x s.y

theorem complete (h : Halts (Two.step p) (Two.stopped p) s) :
    Reaches (controller p) (input s) [] := by
  obtain ⟨k,h⟩ := h
  induction k generalizing s with
  | zero => exact Reaches.one (finish h)
  | succ k ih =>
    by_cases e : Two.stopped p s
    · exact Reaches.one (finish e)
    exact (advance e).trans (ih h)

end Rule30.Penta.Counter
