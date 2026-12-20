import Rule30.CoarseFirst

/-!
Conjugating a flip by one tick affects only three successive bits.
The last effect is controlled by the preceding bit, because the
Boolean interaction has a nonzero mixed derivative.
-/
namespace Rule30.Coarse
open Arithmetic (Tape Transform Signal Agree Unitriangular iterate iterate_add)
open BlockTrace (Local Blind SameAt window)
open Controlled (put put_here put_other)

variable {α : Type} {m n p t i j k : Nat} {d : Tape → α} {x y z : Tape}

variable {g : Corner}

def transport (g : Corner) (i : Nat) : Transform :=
  fun x => act g (base g) (put (undo g (base g) x) i true)

theorem transport_onto (g : Corner) (i : Nat) (x : Tape) :
    ∃ y, transport g i y=x := by
  refine ⟨transport g i x,?_⟩
  simp only [transport,inverse,twice,redo]

theorem initial_delta (g : Corner) (i l : Nat) (x : Tape) :
    delta (transport g i) x l =
      (decide (l=i) ^^
        (drive g (base g) (put (undo g (base g) x) i true) l ^^
          drive g (base g) (undo g (base g) x) l)) := by
  let a := undo g (base g) x
  have e : x l=act g (base g) a l := congrFun (redo g _ _).symm l
  change (act g (base g) (put a i true) l ^^ x l)=_
  rw [e]
  have eq : put a i true l=(a l ^^ decide (l=i)) := by
    by_cases h : l=i <;> simp [put,h]
  simp only [act,eq]
  exact (show ∀a b c d : Bool,(((a ^^ d) ^^ b) ^^ (a ^^ c))=(d ^^ (b ^^ c)) by
    decide) _ _ _ _

def prior (g : Corner) (x : Tape) : Nat → Bool
  | 0 => (base g).1
  | j+1 => x j

theorem next (g : Corner) (x : Tape) (i : Nat) :
    drive g (base g) x (i+1)=gate g (x i) (prior g x i) := by cases i <;> rfl

theorem profile (g : Corner) (i l : Nat) (x : Tape) :
    delta (transport g i) x l =
      if l=i then true
      else if l=i+1 then prior g (undo g (base g) x) i == g.v
      else if l=i+2 then undo g (base g) x (i+1) == g.u
      else false := by
  let u := undo g (base g) x
  rw [initial_delta]
  by_cases a : l=i+1
  · subst l
    have z : prior g (put u i true) i=prior g u i := by
      cases i <;> simp [prior,put]
    rw [next,next,z,put_here,Bool.xor_true]
    rw [Bool.xor_comm (gate g _ _) _,left_diff]
    simp
  by_cases b : l=i+2
  · subst l
    rw [drive,drive,put_other (by omega),put_here,Bool.xor_true]
    rw [Bool.xor_comm (gate g _ _) _,right_diff]
    simp
  have e : drive g (base g) (put u i true) l=drive g (base g) u l := by
    match l with
    | 0 => rfl
    | 1 => rw [drive,drive,put_other (by omega)]
    | l+2 => rw [drive,drive,put_other (by omega),put_other (by omega)]
  rw [e]
  by_cases h : l=i <;> simp [h,a,b,u]

theorem transport_edge (g : Corner) (i : Nat)
    (h : Agree (i+1) x y) (ne : x (i+1)≠y (i+1)) (l : Nat) :
    (delta (transport g i) x l ^^ delta (transport g i) y l)=decide (l=i+1+1) := by
  have p : prior g (undo g (base g) x) i=prior g (undo g (base g) y) i := by
    cases i with
    | zero => rfl
    | succ i => exact invert_agree _ h i (by omega)
  rw [profile,profile,p]
  by_cases a : l=i+2
  · subst l
    simp only [show i+2≠i by omega,show i+2≠i+1 by omega,if_false,if_true]
    exact compare (invert_changed _ h ne) _
  simp [a]

end Rule30.Coarse
