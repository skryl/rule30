import Rule30.FlareResidueFifo

namespace Rule30.TagResidue

open HiddenTile.Ivy.Fifo (Word line cursor table tick takeOne)
variable {p : CTS.Program} {w : Word} {i j t k : Nat}

/-- A finite suffix of zeros can be ignored. Either the remaining queue
drains or there is a definite next high with the compressed successor. -/
theorem locate (v : Word) (e : line p w t=v) :
    (∃ j, line p w (t+j)=[] ∧ (view p w t).ones=[]) ∨
    (∃ j r u, line p w (t+j)=true::u ∧
      (view p w t).ones=r::(scan (cursor p (t+j+1)) u).ones ∧
      view p w (t+j+1)=pop (view p w t)) := by
  induction v generalizing t with
  | nil => exact .inl ⟨0,e,by rw [view,e];rfl⟩
  | cons b v ih =>
    cases b
    · have q : line p w (t+1)=v := by rw [tick,e];rfl
      rw [←waitBit e]
      rcases ih q with (⟨j,h,g⟩|⟨j,r,u,h,g,d⟩)
      · exact .inl ⟨1+j,by rw [←Nat.add_assoc];exact h,g⟩
      exact .inr ⟨1+j,r,u,by rw [←Nat.add_assoc];exact h,
        by rw [←Nat.add_assoc];exact g,by rw [←Nat.add_assoc t 1];exact d⟩
    refine .inr ⟨0,cursor p t,v,e,?_,highBit e⟩
    simp only [view,e,scan,advance_cursor,↓reduceIte,Nat.add_zero]


theorem drainToEmpty (e : (after (view p w t) k).ones=[]) :
    ∃ j, line p w j=[] := by
  induction k generalizing t with
  | zero =>
    rw [after] at e
    rcases locate _ (show line p w t=_ from rfl) with (⟨j,h,_⟩|⟨j,r,u,_,a,_⟩)
    · exact ⟨_,h⟩
    rw [e] at a
    contradiction
  | succ k ih =>
    rcases locate _ (show line p w t=_ from rfl) with (⟨j,h,_⟩|⟨j,r,u,_,_,a⟩)
    · exact ⟨_,h⟩
    rw [afterStart,←a] at e
    exact ih e

def launch (p : CTS.Program) (w : Word) := scan (cursor p 0) w

theorem exhaustion (p : CTS.Program) (w : Word) :
    drains (launch p w) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  change drains (view p w 0) ↔ ∃ j, line p w j=[]
  constructor
  · rintro ⟨k,h⟩
    exact drainToEmpty h
  rintro ⟨t,h⟩
  have g := done h
  clear h
  induction t with
  | zero => exact g
  | succ t ih => exact ih (earlier t g)


end Rule30.TagResidue
