import Rule30.ForwardLoomBobbinDuetReset
import Rule30.TwoMachine

/-! The ordinary two-counter instructions, each with independent
arbitrary continuations for its outgoing edges. A finite number of
instructions may be unfolded without using either initial value. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Duet

variable {Q : Type}

abbrev Table (Q : Type) := Q → Control
abbrev Program (Q : Type) := Q → Two.Instr Q

def frame (f : Table Q) (s : Two.Config Q) := loadPair (f s.pc) s.x s.y

def issue (p : Program Q) (f : Table Q) (q : Q) : Control :=
  match p q with
  | .incX r => rotate (inc (rotate (f r)))
  | .incY r => inc (f r)
  | .decX r z => rotate (dec (rotate (f r)) (rotate (f z)))
  | .decY r z => dec (f r) (f z)
  | .halt => f q

theorem step (p : Program Q) (f : Table Q) (s : Two.Config Q) :
    Reach (frame (issue p f) s) (frame f (Two.step p s)) := by
  rcases s with ⟨q,x,y⟩
  cases e : p q with
  | halt =>
    simp only [frame,issue,Two.step,e]
    exact Reach.refl _
  | incX r =>
    simp only [frame,issue,Two.step,e]
    exact (swap _ _ _).thenDo ((Reach.full (increment _ _ _)).thenDo (swap _ _ _))
  | incY r =>
    simp only [frame,issue,Two.step,e]
    exact Reach.full (increment _ _ _)
  | decX r z =>
    cases x with
    | zero =>
      simp only [frame,issue,Two.step,e,if_true]
      exact (swap _ _ _).thenDo ((Reach.full (zero _ _ _)).thenDo (swap _ _ _))
    | succ x =>
      simp only [frame,issue,Two.step,e,Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
      exact (swap _ _ _).thenDo ((Reach.full (decrement _ _ _ _)).thenDo (swap _ _ _))
  | decY r z =>
    cases y with
    | zero =>
      simp only [frame,issue,Two.step,e,if_true]
      exact Reach.full (zero _ _ _)
    | succ y =>
      simp only [frame,issue,Two.step,e,Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
      exact Reach.full (decrement _ _ _ _)

def program (p : Program Q) (f : Table Q) : Nat → Table Q
  | 0 => f
  | n+1 => issue p (program p f n)

theorem after (p : Program Q) (f : Table Q) (n : Nat) (s : Two.Config Q) :
    Reach (frame (program p f n) s) (frame f (iterateSource (Two.step p) s n)) := by
  induction n generalizing s with
  | zero => exact Reach.refl _
  | succ n ih =>
    rw [program,iterateSource]
    exact (step p (program p f n) s).thenDo (ih _)

end Rule30.ForwardLoom.Bobbin.Fifo.Duet
