import Rule30.ForwardLoomRejoin

namespace Rule30.ForwardLoom.Rejoin
open Seam Watched Watched.Control

variable {w : Plan} {x : Nat} (g : fits w x=true)
include g

theorem through (p : Rail) :
    run (visit w p x) (2*w.length)=build p (sweep w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih =>
    obtain ⟨c,d⟩ := a
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm,run_add,pair _ _ _ _ _ g,sweep]
    rw [fits,Bool.and_eq_true] at g
    exact ih g.2

theorem high (p : Rail) (j : Nat) (l : j<w.length) :
    beat (visit w p x) j=true := by
  induction w generalizing x j with
  | nil => simp at l
  | cons a w ih =>
    obtain ⟨c,d⟩ := a
    cases j with
    | zero =>
      rw [beat,show 2*0+1=1 from rfl,advance _ _ _ _ _ g]
      rfl
    | succ j =>
      rw [beat,show 2*(j+1)+1=2+(2*j+1) by omega,run_add,pair _ _ _ _ _ g]
      rw [fits,Bool.and_eq_true] at g
      exact ih g.2 _ (Nat.lt_of_succ_lt_succ l)

theorem route (p : Rail) :
    Recall.Travel (visit w p x) (2*w.length) (build p (sweep w x)) := by
  refine ⟨through g _,?_⟩
  intro j l e
  exact Bool.false_ne_true ((adjacent e).symm.trans (high g p _ (by omega)))

end Rule30.ForwardLoom.Rejoin
