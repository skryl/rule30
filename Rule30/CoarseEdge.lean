import Rule30.CoarseSuffix

/-! The derivative of an admissible transformation compares two
inputs whose first difference is at j. We use transformations
for which the difference vector changes at j+1 only. -/
namespace Rule30.Coarse
open Arithmetic (Tape Transform Signal Agree Unitriangular iterate iterate_add)
open BlockTrace (Local Blind SameAt window)
open Controlled (put put_here put_other)

variable {α : Type} {m n p t i j k : Nat} {d : Tape → α} {x y z : Tape}

variable {g : Corner}

def Flip (d : Tape → α) (j : Nat) : Prop :=
  ∀x y, d x=d y → d (put x j true)=d (put y j true)

def delta (f : Transform) (x : Tape) (l : Nat) : Bool := f x l ^^ x l

def Edge (d : Tape → α) (j : Nat) : Prop :=
  ∃ f : Transform, (∀z,∃u,f u=z) ∧ (∀x y,d (f x)=d (f y) ↔ d x=d y) ∧
    ∀x y,Agree j x y → x j≠y j →
      ∀l,(delta f x l ^^ delta f y l)=decide (l=j+1)

theorem difference {f : Transform}
    (h : ∀l,(delta f x l ^^ delta f y l)=decide (l=j+1)) (l : Nat) :
    (f x l ^^ f y l) = ((x l ^^ y l) ^^ decide (l=j+1)) := by
  rw [←h,delta,delta]
  exact (show ∀a b c d : Bool,(a ^^ b)=((c ^^ d) ^^ ((a ^^ c) ^^ (b ^^ d))) by decide)
    _ _ _ _

theorem twice (x : Tape) (j : Nat) : put (put x j true) j true=x := by
  funext l
  by_cases e : l=j
  · simp [e]
  rw [put_other e,put_other e]

theorem negated {a b : Bool} (ne : a≠b) : a=(!b) := by
  cases a <;> cases b <;> first | rfl | contradiction

theorem Edge.advance (e : Edge d j) (f : Flip d j) : Flip d (j+1) := by
  obtain ⟨op,onto,respect,h⟩ := e
  have step (x : Tape) :
      op (put x j true)=put (put (op x) j true) (j+1) true := by
    have a := h (put x j true) x (Controlled.put_before _ _ (by omega)) (by simp)
    funext l
    have b := difference a l
    by_cases e : l=j
    · subst l
      rw [put_other (by omega)] -- outer edit, at j+1
      simp at b ⊢
      exact negated b
    by_cases q : l=j+1
    · subst l
      simp only [put_here,put_other (show j+1≠j by omega)] at b ⊢
      simp at b ⊢
      exact negated b
    rw [put_other q,put_other e]
    simpa [put,e,q] using b
  intro x y a
  obtain ⟨u,hu⟩ := onto (put x j true)
  obtain ⟨v,hv⟩ := onto (put y j true)
  have b := (respect u v).mp (by rw [hu,hv]; exact f _ _ a)
  have c := (respect _ _).mpr (f _ _ b)
  rwa [step,step,hu,hv,twice,twice] at c

theorem invert_agree (s : Signal) (e : Agree j x y) :
    Agree j (undo g s x) (undo g s y) := by
  induction j with
  | zero => exact fun _ l => nomatch l
  | succ j ih =>
    have a := ih fun i l => e i (by omega)
    intro i l
    by_cases eq : i=j
    · subst i
      have h := triangular g s _ _ j a
      rw [redo,redo,e j (by omega)] at h
      simpa using h.symm
    exact a i (by omega)

theorem invert_changed (s : Signal) (e : Agree j x y) (ne : x j≠y j) :
    undo g s x j ≠ undo g s y j := by
  intro eq
  have h := triangular g s _ _ j (invert_agree (g:=g) s e)
  rw [redo,redo,eq] at h
  exact ne (by simpa using h)

theorem inverse (s : Signal) (x : Tape) : undo g s (act g s x)=x := by
  funext i
  suffices a : ∀j,Agree j (undo g s (act g s x)) x from a (i+1) _ (by omega)
  intro j
  induction j with
  | zero => exact fun _ l => nomatch l
  | succ j ih =>
    intro l b
    by_cases e : l=j
    · subst l
      have q := triangular g s _ _ j ih
      rw [redo] at q
      simpa using q.symm
    exact ih l (by omega)

end Rule30.Coarse
