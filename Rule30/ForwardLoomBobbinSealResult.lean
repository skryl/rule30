import Rule30.ForwardLoomBobbinSealFlow

/-! Autonomous phase closure rules out even substitution growth.
A repeating route of at most four sweeps whose first output extends
its input must repeat the entire residue word by generation 58. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Seal
open Action (act below)
open Clone (Closes orbit)
set_option Elab.async false

variable {p : Digit} {s w y : Tape}

theorem stop (l : s.length≤4) (e : below w s=w++y) (h : Closes p s w 58) :
    orbit s w 59=orbit s w 58 := by
  have v := painting l e
  have u := Clone.increments e 58
  unfold Closes at h
  rw [u.1] at h
  have d : (Clone.gen (act w s,y) 58).2=[] := by
    by_cases k : (Clone.gen (act w s,y) 58).2=[]
    · exact k
    exfalso
    have a := v.2 k
    rw [prev_eq h] at a
    exact Bool.noConfusion (a.symm.trans v.1)
  rw [u.2,d,List.append_nil]

theorem cycle (l : s.length≤4) (e : below w s=w++y)
    (h : ∀n≤58, Closes p s w n) :
    turns (turns ⟨p,w⟩ (s.length*58)) s.length=turns ⟨p,w⟩ (s.length*58) := by
  rw [←turns.add,←Nat.mul_succ,Clone.real l e h,Clone.real l e h,stop l e (h _ (Nat.le_refl _))]

/-- At most 232 sweeps elapse before the original FIFO is periodic. -/
theorem periodic (l : s.length≤4) (e : below w s=w++y)
    (h : ∀n≤58, Closes p s w n) (n : Nat) :
    turns ⟨p,w⟩ (s.length*58+n+s.length)=turns ⟨p,w⟩ (s.length*58+n) := by
  rw [Nat.add_right_comm,turns.add,turns.add,cycle l e h,turns.add]

end Rule30.ForwardLoom.Bobbin.Fifo.Seal
