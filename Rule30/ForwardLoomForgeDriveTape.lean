import Rule30.ForwardLoomForgeDriveRecord

/-! Read all the waiting entries and all the newly emitted entries
from one row. Entries before the cut are newer than every remaining
old entry. The cut is an argument of the proof readout. -/
namespace Rule30.ForwardLoom.Forge.Drive

def train (f : Int → Word) : Int → Nat → Word
  | _,0 => []
  | p,n+1 => f p ++ train f (p-1) n

def fifo (x : Row) (n : Nat) (p : Int) (i : Nat) :=
  train (prior x) (p-↑i) (n-i) ++ train (fresh x) p i

theorem scan (f : Int → Word) (p : Int) (a : Bool) (w : Word)
    (g : ∀i : Nat,∀l : i<w.length,f (p-↑i)=issue a w[i]) :
    train f p w.length=pile a w := by
  induction w generalizing p with
  | nil => rfl
  | cons b w ih =>
    have z := g 0 (by simp)
    simp only [Int.natCast_zero,Int.sub_zero,List.getElem_cons_zero] at z
    rw [List.length_cons,train,z,pile_cons]
    congr 1
    apply ih
    intro i l
    rw [show p-1-↑i=p-↑(i+1:Nat) by omega,g (i+1) (by simp [l]),List.getElem_cons_succ]

variable {w : Word} (q : Unmarked w) (k i : Nat)

include q

theorem waiting :
    train (prior (run (board w) (period*k+67))) (↑k-↑w.length-↑i) (w.length-i)=
      pile false (w.drop i) := by
  rw [←List.length_drop]
  apply scan
  intro r h
  rw [List.length_drop] at h
  rw [List.getElem_drop]
  exact (slot_pair q (by omega) (by omega)).1

theorem produced (h : i≤w.length) :
    train (fresh (run (board w) (period*k+67))) (↑k-↑w.length) i=
      pile (odd w.length) (w.take i) := by
  have a := scan (fresh (run (board w) (period*k+67))) (↑k-↑w.length)
    (odd w.length) (w.take i)
  have g : ∀r : Nat,∀l : r<(w.take i).length,
      fresh (run (board w) (period*k+67)) (↑k-↑w.length-↑r)=
        issue (odd w.length) (w.take i)[r] := by
    intro r l
    rw [List.getElem_take]
    rw [List.length_take] at l
    exact (slot_pair q (by omega) (by omega)).2
  simpa [List.length_take,Nat.min_eq_left h] using a g

theorem state {j : Nat} (u : Admitted w j) (h : i≤w.length) :
    (epoch w (depth w j i)).tape=
      fifo (run (board w) (period*k+67)) w.length (↑k-↑w.length) i := by
  rw [fifo,waiting q,produced q _ _ h,rotation q u]
  rfl

end Rule30.ForwardLoom.Forge.Drive
