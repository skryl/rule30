import Rule30.TransitSpoolReturn

/-!
Cut out the program at the first selected date. No low inputs
are copied from the preparation. At every subsequent instruction
the very same wires and scratch area may contain arbitrary data.
-/
namespace Rule30.Transit.Spool
open Ruler (frame)

theorem Effect.next {x y z : Row} {k : Nat} {a b : Bool}
    (h : Effect k x y a) (g : Effect k x z (a ^^ b)) :
    Effect k y z b := by
  refine ⟨g.1.trans h.1.symm,?_,fun j l => (g.2.2 j l).trans (h.2.2 j l).symm⟩
  rw [h.1,h.2.1,g.2.1]
  cases x (-1) <;> simp [Bool.xor_assoc]

namespace Table

variable {k n i j w : Nat} {x : Row} (s : Table k n)

def width := s.height+s.height+1
def cut (w : Nat) : Row := fun j =>
  if j<s.height then s.source w j else decide (j=2*↑s.height)
def program (w i : Nat) := frame (s.cut w) (s.date i)
def Ready (w i : Nat) (x : Row) := ∀ j≥0, x j=s.program w i j
def wait (i : Nat) := s.date (i+1)-s.date i

theorem blank (w : Nat) : Blank (s.cut w) s.width := by
  intro j l
  unfold width at l
  rw [cut,if_neg (by omega),decide_eq_false (by omega)]

theorem bound (l : i≤n) : s.date i≤s.width := by
  have := s.progress l (Nat.le_refl _)
  unfold width height
  omega

theorem input (h : s.Ready w i x) (t : Nat) : Blank (frame x t) s.width := by
  apply Blank.keep
  intro j l
  rw [h _ (by omega)]
  exact ((s.blank _).keep _) j l

theorem wait_add (b : i<n) : s.date i+s.wait i=s.date (i+1) :=
  Nat.add_sub_of_le (s.progress (Nat.le_succ _) b)

theorem moves (h : s.Ready w i x) (b : i<n) :
    s.Ready w (i+1) (frame x (s.wait i)) := by
  intro j l
  rw [Ruler.same h _ j l,program,program,← Ruler.add,s.wait_add b]

theorem operation (h : s.Ready w i x) (u : w<2^n) (b : i<n) :
    Effect k x (frame x (s.wait i)) (w.testBit i) := by
  obtain ⟨e,q⟩ := rewind (s.blank w) h (s.bound (Nat.le_of_lt b)) k
  let y := frame x (period s.width k-s.date i)
  have r : ∀ j : Int, 0≤j → j<s.height → y j=s.source w j := by
    intro j l v
    exact (e _ l).trans (if_pos v)
  have a := (s.raw r u (Nat.le_of_lt b)).next (b:=w.testBit i) (s.raw r u b)
  have c (j : Int) (l : -2-↑k≤j) : frame y (s.date i) j=x j := by
    simpa only [Nat.add_zero,Ruler.origin] using q 0 j l
  have d (j : Int) (l : -2-↑k≤j) :
      frame y (s.date (i+1)) j=frame x (s.wait i) j := by
    simpa only [s.wait_add b] using q (s.wait i) j l
  refine ⟨?_,?_,?_⟩
  · rw [← d _ (by omega),← c _ (by omega),a.1]
  · rw [← d _ (by omega),← c _ (by omega),← c _ (by omega),a.2.1]
  intro j v
  rw [← d _ (by omega),← c _ (by omega),a.2.2 j v]

end Table
end Rule30.Transit.Spool
