import Rule30.ForwardLoomBobbinCloneTail
import Rule30.ForwardLoomBobbinScaleFlow

/-! A finite test for perpetual closure of prefix-extending routes.
The head phase at the end of each block must be its initial phase.
The intermediate phases, too, must agree with this route. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Clone
open Action (act below)
set_option Elab.async false

variable {p : Digit} {s w y : Tape}

def Closes (p : Digit) (s w : Tape) (n : Nat) : Prop :=
  p::act (orbit s w n) s=s++[p]

theorem criterion (l : s.length≤4) (e : below w s=w++y) :
    (∀n, Closes p s w n) ↔ ∀n≤58, Closes p s w n := by
  refine ⟨fun h n _=>h n,?_⟩
  intro h n
  by_cases b : n≤58
  · exact h _ b
  obtain ⟨q,v,m,_,g⟩ := tail l e
  have f := h 58 (Nat.le_refl _)
  unfold Closes at f ⊢
  rw [(g 0).1] at f
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge b)
  rw [(g d).1]
  exact f

/-- Apply the original five-rule FIFO. The fixed external history
can be discarded once the finite closure tests have passed. -/
theorem real (l : s.length≤4) (e : below w s=w++y)
    (h : ∀n≤58, Closes p s w n) (n : Nat) :
    turns ⟨p,w⟩ (s.length*n)=⟨p,orbit s w n⟩ := by
  induction n with
  | zero => rw [Nat.mul_zero];rfl
  | succ n ih =>
    rw [Nat.mul_succ,turns.add,ih]
    exact Scale.closes ((criterion l e).2 h n)

end Rule30.ForwardLoom.Bobbin.Fifo.Clone
