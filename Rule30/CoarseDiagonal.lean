import Rule30.CoarseRule

/-!
A physical exterior can be chosen with an active diagonal on
each of two neighboring fast rays. The trick is to prescribe a
different time on each spatial column, starting at the east.
-/
namespace Rule30.Coarse
open Arithmetic (Tape Transform Signal Agree Unitriangular iterate iterate_add)
open BlockTrace (Local Blind SameAt window)
open Controlled (put put_here put_other)

variable {α : Type} {m n p t i j k : Nat} {d : Tape → α} {x y z : Tape}

variable (g : Corner)

theorem cone (t i : Nat) (h : ∀j,i≤j → j≤i+2*t → x j=y j) :
    field g x t i=field g y t i := by
  induction t generalizing i with
  | zero => exact h i (by omega) (by omega)
  | succ t ih =>
    have e (j : Nat) (a : i≤j) (b : j≤i+2) : field g x t j=field g y t j :=
      ih j (fun k l r => h k (by omega) (by omega))
    simp only [field,e i (by omega) (by omega),e (i+1) (by omega) (by omega),
      e (i+2) (by omega) (by omega)]

theorem permute (x : Tape) (t i : Nat) :
    field g (put x i true) t i = !field g x t i := by
  induction t with
  | zero => simp [field,put_here]
  | succ t ih =>
    have e (j : Nat) (l : i<j) : field g (put x i true) t j=field g x t j :=
      cone g t j (fun k a _ => put_other (by omega) _ _)
    simp only [field,ih,e (i+1) (by omega),e (i+2) (by omega)]
    simp

/-- In the moving frame a finite graph of dates over the sites can
carry any prescribed string. This does not freely prescribe a time
series on even one of the sites. -/
theorem assign (dates : Nat → Nat) (bits : Tape) (lo n : Nat) :
    ∃z,∀i,lo≤i → i<lo+n → field g z (dates i) i=bits i := by
  induction n generalizing lo with
  | zero => exact ⟨bits,fun i l r => by omega⟩
  | succ n ih =>
    obtain ⟨z,e⟩ := ih (lo+1)
    by_cases b : field g z (dates lo) lo=bits lo
    · refine ⟨z,fun i l r => ?_⟩
      by_cases j : i=lo
      · rwa [j]
      exact e i (by omega) (by omega)
    refine ⟨put z lo true,fun i l r => ?_⟩
    by_cases j : i=lo
    · rw [j,permute]
      revert b
      generalize field g z (dates lo) lo=a
      generalize bits lo=c
      cases a <;> cases c <;> decide
    refine (cone g (dates i) i (y:=z) ?_).trans (e i (by omega) (by omega))
    exact fun k a _ => put_other (by omega) _ _

/-- A change at i+2t reaches i at date t when the indicated
intervening sites on the fastest path have their active value. -/
theorem fast (z : Tape) (t i : Nat)
    (active : ∀r,r<t → field g z r (i+2*(t-r)-1)=g.u) :
    field g (put z (i+2*t) true) t i= !field g z t i := by
  induction t generalizing i with
  | zero => simp [field,put_here]
  | succ t ih =>
    have e (j : Nat) (l : j≤i+1) :
        field g (put z (i+2*(t+1)) true) t j=field g z t j :=
      cone g t j (fun k _ b => put_other (by omega) _ _)
    have a : field g z t (i+1)=g.u := by
      simpa only [show i+2*(t+1-t)-1=i+1 by omega] using active t (by omega)
    have f : field g (put z (i+2*(t+1)) true) t (i+2)= !field g z t (i+2) := by
      rw [show i+2*(t+1)=i+2+2*t by omega]
      apply ih
      intro r h
      rw [show i+2+2*(t-r)-1=i+2*(t+1-r)-1 by omega]
      exact active r (by omega)
    simp only [field,e i (by omega),e (i+1) (by omega),f,a]
    have q := right_sensitive g (field g z t (i+2))
    revert q
    generalize gate g g.u (field g z t (i+2))=b
    generalize gate g g.u (!field g z t (i+2))=c
    generalize field g z t i=d
    cases b <;> cases c <;> cases d <;> decide

end Rule30.Coarse
