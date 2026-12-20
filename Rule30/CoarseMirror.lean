import Rule30.CoarseRigidity

/-! Reflection preserves rigidity. Reindex the *ends* of the
blocks and reverse each word. The drift changes sign. -/
namespace Rule30.Coarse
open Arithmetic (Tape Transform Signal Agree Unitriangular iterate iterate_add)
open BlockTrace (Local Blind SameAt window)
open Controlled (put put_here put_other)

variable {α : Type} {m n p t i j k : Nat} {d : Tape → α} {x y z : Tape}

variable {f : Rule} {s : Int}

def mirror (f : Rule) : Rule := fun a b c => f c b a

def reflect (m : Nat) (x : Row) : Row := fun i => x (1-m-i)

def reverse (m : Nat) (x : Tape) : Tape := fun j => x (m-1-j)

theorem reflect_run (m : Nat) (f : Rule) (x : Row) (t : Nat) :
    run (mirror f) (reflect m x) t=reflect m (run f x t) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext i
    simp only [run,mirror,ih,reflect]
    congr 2 <;> omega

theorem reverse_local (loc : Local m d) : Local m (d ∘ reverse m) := by
  intro x y e
  apply loc
  exact fun i l => e (m-1-i) (by omega)

theorem reverse_twice (m : Nat) (x : Tape) : Agree m (reverse m (reverse m x)) x := by
  intro i l
  unfold reverse
  rw [show m-1-(m-1-i)=i by omega]

theorem reverse_window (loc : Local m d) (x : Row) (i : Int) :
    d (window (reflect m x) i)=(d ∘ reverse m) (window x (-i)) := by
  apply loc
  intro j h
  simp only [reflect,window,reverse]
  congr 1
  omega

theorem reverse_same (loc : Local m d) (x y : Row) (i : Int) :
    SameAt m d (reflect m x) (reflect m y) i ↔
      SameAt m (d ∘ reverse m) x y (-i) := by
  constructor
  · intro e k
    have a := e (-k)
    rwa [reverse_window loc,reverse_window loc,
      show -(i+-k*m)= -i+k*m by rw [Int.neg_mul];omega] at a
  · intro e k
    rw [reverse_window loc,reverse_window loc,
      show -(i+k*m)= -i+-k*m by rw [Int.neg_mul];omega]
    exact e (-k)

theorem Determines.reverse_rule (loc : Local m d) (h : Determines (mirror f) m p s d) :
    Determines f m p (-s) (d ∘ reverse m) := by
  intro x y e
  apply (reverse_same loc _ _ s).mp
  rw [←reflect_run,←reflect_run]
  apply h
  apply (reverse_same loc _ _ 0).mpr
  simpa only [Int.neg_zero] using e

theorem Rigid.mirror_rule (q : Rigid f) : Rigid (mirror f) := by
  intro α m p s d hp loc h
  have e (x : Tape) : (d ∘ reverse m) (reverse m x)=d x := loc (reverse_twice _ _)
  rcases q hp (reverse_local loc) (h.reverse_rule loc) with a|a
  · exact Or.inl fun x y => by rw [←e x,←e y];exact a _ _
  right
  intro x y eq i l
  have j := a (reverse m x) (reverse m y) (by rwa [e,e]) (m-1-i) (by omega)
  simpa only [reverse,show m-1-(m-1-i)=i by omega] using j

end Rule30.Coarse
