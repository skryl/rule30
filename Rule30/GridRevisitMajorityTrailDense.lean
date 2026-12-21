import Rule30.GridRevisitMajorityTrailSparse

/-!
A run of zeros on one moving ray is exactly a contiguous blank triangle base. Within a family with common eastern continuation, one such report accepts at most one possible earlier dense word.
-/
namespace Rule30.Grid.Revisit.Majority.Trail.Dense
open Ruler (frame)
set_option maxHeartbeats 3500000
set_option maxRecDepth 3500
set_option Elab.async false
variable {x y z : Row} {j i : Int} {n d k p t : Nat}

def Window (x : Row) (t n : Nat) := ∀s≤n,Rule30.run x (t+s) (↑(t+s:Nat))=false

def Empty (x : Row) (n : Nat) := ∀i : Int,0≤i → i≤2*n → x i=false

theorem cone (x : Row) (n : Nat) (j : Int) :
    (∀s≤n,frame x s j=false) ↔ ∀i : Int,j≤i → i≤j+2*n → x i=false := by
  constructor
  · induction n generalizing j with
    | zero =>
      intro h i a b
      rw [show i=j by omega,←Ruler.origin x]
      exact h 0 (by decide)
    | succ n ih =>
      intro h i a b
      have m (s : Nat) (l : s≤n) :
          frame x s (j+1)=false ∧ frame x s (j+2)=false := by
        have w:=h (s+1) (by omega)
        rw [Sparse.next,h s (by omega)] at w
        simpa using w
      by_cases e : i=j
      · rw [e,←Ruler.origin x]
        exact h 0 (by omega)
      by_cases e : i=j+1
      · rw [e,←Ruler.origin x]
        exact (m 0 (by omega)).1
      exact ih (j:=j+2) (fun s l=>(m s l).2) i (by omega) (by omega)
  intro h s l
  rw [Sparse.hold (fun i a b=>h i (by omega) (by omega)),h j (by omega) (by omega)]

theorem window : Window x t n ↔ Empty (frame x t) n := by
  have h:=cone (frame x t) n 0
  simp only [← Ruler.add,Int.zero_add] at h
  simpa [Window,Empty,frame] using h

theorem reject (a : Window x t n) (d : Rightmost x y j) (l : 0≤j) (r : j≤2*n) :
    ¬Window y t n := by
  intro b
  exact (Ruler.front d t).1 ((window.mp a j l r).trans (window.mp b j l r).symm)

theorem shows (a : Window x t n) (d : Rightmost x y j) (l : 0≤j) (r : j≤2*n) :
    ∃s≤n,Rule30.run y (t+s) (↑(t+s:Nat))=true := by
  apply Classical.byContradiction
  intro u
  apply reject a d l r
  intro s h
  cases e : Rule30.run y (t+s) (↑(t+s:Nat))
  · rfl
  exact False.elim (u ⟨s,h,e⟩)

end Rule30.Grid.Revisit.Majority.Trail.Dense
