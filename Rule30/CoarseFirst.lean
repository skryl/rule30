import Rule30.CoarseEdge

/-!
Two equal-duration substitutions give the first unconditional flip,
and a conditional flip of bit one that distinguishes values of bit zero.
-/
namespace Rule30.Coarse
open Arithmetic (Tape Transform Signal Agree Unitriangular iterate iterate_add)
open BlockTrace (Local Blind SameAt window)
open Controlled (put put_here put_other)

variable {α : Type} {m n p t i j k : Nat} {d : Tape → α} {x y z : Tape}

variable {g : Corner}

def change (g : Corner) (s : Signal) : Transform :=
  fun x => act g s (undo g (base g) x)

theorem Independent.substitute (h : Independent g d) (s : Signal) (x y : Tape) :
    d (change g s x)=d (change g s y) ↔ d x=d y := by
  simpa only [change,redo] using h s (undo g (base g) x) (undo g (base g) y)

theorem change_onto (g : Corner) (s : Signal) (x : Tape) :
    ∃y,change g s y=x := by
  exact ⟨act g (base g) (undo g s x),by rw [change,inverse,redo]⟩

theorem changed (g : Corner) (s : Signal) (x : Tape) (j : Nat) :
    delta (change g s) x j =
      (drive g s (undo g (base g) x) j ^^ drive g (base g) (undo g (base g) x) j) := by
  let u := undo g (base g) x
  have e : x j=act g (base g) u j := congrFun (redo g _ _).symm j
  change (act g s u j ^^ x j)=_
  rw [e]
  change ((u j ^^ drive g s u j) ^^ (u j ^^ drive g (base g) u j))=_
  exact (show ∀a b c : Bool,((a ^^ b) ^^ (a ^^ c))=(b ^^ c) by decide) _ _ _

theorem Independent.start (h : Independent g d) : Flip d 0 := by
  have flip (x : Tape) : change g (g.u,g.v) x=put x 0 true := by
    funext j
    have w := changed g (g.u,g.v) x j
    match j with
    | 0 =>
      simp [drive,base,right_diff,delta] at w
      simpa using negated w
    | 1 => simpa [drive,base,delta,put] using w
    | j+2 => simpa [drive,base,delta,put] using w
  intro x y eq
  rw [←flip,←flip]
  exact (h.substitute _ _ _).mpr eq

theorem compare {a b : Bool} (ne : a≠b) (c : Bool) :
    ((a == c) ^^ (b == c))=true := by
  cases a <;> cases b <;> cases c <;> first | rfl | contradiction

theorem Independent.first (h : Independent g d) : Edge d 0 := by
  let s : Signal := (!g.u,!g.v)
  refine ⟨change g s,change_onto g s,h.substitute s,?_⟩
  intro x y a ne l
  have e (x : Tape) :
      delta (change g s) x 1 = (undo g (base g) x 0 == g.u) := by
    rw [changed]
    change (gate g _ (!g.u) ^^ gate g _ g.u)=_
    rw [Bool.xor_comm,right_diff]
  match l with
  | 0 =>
    simp only [changed,drive,Bool.xor_self]
    rfl
  | 1 =>
    rw [e,e]
    exact compare (invert_changed _ a ne) g.u
  | l+2 => simp [changed,drive]

end Rule30.Coarse
