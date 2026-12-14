import Rule30.WatchTreePass

namespace Rule30.Watched.Control.Edge.Descent.Tree

private theorem low (x : Nat) :
    x%2=if x.testBit 0 then 1 else 0 := by
  rw [initial x 1 0 (by decide)]
  rcases (show x%2=0 ∨ x%2=1 by omega) with h|h <;>
    simp only [show 2^1=2 by rfl,h] <;> decide

theorem correct {p : Bool} {s t : Tree} {n h v f : Nat}
    (b : t.bounded n=true) (ok : verify p f h s t v=true) (x : Nat) :
    accepts p f (s.rank x) (t.rank (output v x))=true := by
  induction h generalizing s t n v x with
  | zero => exact safe b ok _ _
  | succ h ih =>
    change (enough p f s t ||
      (verify p f h s.left (t.child (stencil v)) (v >>> 1) &&
       verify p f h s.right (t.child (stencil (v+256))) ((v+256) >>> 1)))=true at ok
    rw [Bool.or_eq_true] at ok
    rcases ok with e|e
    · exact safe b e _ _
    rw [Bool.and_eq_true] at e
    rw [rank_step,rank_step t,bit,next,low]
    cases k : x.testBit 0 with
    | false =>
      simp only [Bool.false_eq_true,if_false, Nat.mul_zero,Nat.add_zero]
      exact ih (follow b _) e.1 _
    | true =>
      simp only [if_true,Nat.mul_one]
      exact ih (follow b _) e.2 _

end Rule30.Watched.Control.Edge.Descent.Tree
