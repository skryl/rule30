import Rule30.ForwardLoomRecallFrame

/-! A common quiet interval following the write. Any desired
comparison rail follows the interval without an intervention. -/
namespace Rule30.ForwardLoom.Recall
open Seam Watched Watched.Control

def wait (k : Nat) := List.replicate k true
def awake (u : Word) (k : Nat) := high k (value u)
def fromTape (u : Word) (k : Nat) (p : Rail) := writer u (pre (wait k) p)
def release (u : Word) (k : Nat) := 20*u.length+k

structure Travel (X : Row) (t : Nat) (Y : Row) : Prop where
  eq : run X t=Y
  safe : Probe.Blank X t

variable {X Y Z : Row} {n m : Nat} (g : Travel X n Y)
include g

theorem Travel.after (j : Nat) : gapAt Y j ↔ gapAt X (n+j) := by
  rw [gapAt,gapAt,Nat.add_assoc,run_add X n,run_add X n,g.eq]

theorem Travel.join (h : Travel Y m Z) : Travel X (n+m) Z := by
  refine ⟨by rw [run_add,g.eq,h.eq],?_⟩
  intro i l v
  by_cases a : i<n
  · exact g.safe _ a v
  exact h.safe (i-n) (by omega) ((g.after _).mpr (by rw [Nat.add_sub_of_le (by omega)];exact v))

theorem Travel.loud (h : firstGap Y m) : firstGap X (n+m) :=
  ⟨(g.after _).mp h.1,(g.join (show Travel Y m (run Y m) from ⟨rfl,h.2⟩)).safe⟩

theorem Travel.quiet (h : ¬doubleLow Y) : ¬doubleLow X := by
  rintro ⟨i,e⟩
  by_cases a : i<n
  · exact g.safe _ a e
  exact h ⟨i-n,(g.after _).mpr (by rw [Nat.add_sub_of_le (by omega)];exact e)⟩

omit g

theorem waiting (k x : Nat) (p : Rail) :
    Travel (line (wait k) p x) k (build p (high k x)) := by
  induction k generalizing x with
  | zero => exact ⟨rfl,by intro i l;omega⟩
  | succ k ih =>
    have e : run (line (wait (k+1)) p x) 1=line (wait k) p (tick true x) := by
      rw [wait,List.replicate_succ]
      exact Watched.Control.one _ _ _ (by simp)
    constructor
    · rw [Nat.add_comm,run_add,Nat.add_comm 1 k,e,high,(ih _).eq]
    apply Probe.Blank.prepend rfl
    rw [e]
    exact (ih _).safe

theorem readyAt {u : Word} {q : Bool} (h : Prefix u q n) (k : Nat) (p : Rail) :
    Travel (fromTape u k p) (release u k) (build p (awake u k)) := by
  have e : Travel (fromTape u k p) (20*u.length) (line (wait k) p (value u)) :=
    ⟨(wrote h _).1.eq,(wrote h _).2⟩
  exact e.join (waiting _ _ _)

end Rule30.ForwardLoom.Recall
