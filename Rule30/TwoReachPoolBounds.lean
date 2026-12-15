import Rule30.TwoReachPoolTrace

/-!
A signed displacement produces a test 0 < x+d or its negation.
For each register retain only the smallest positive-test displacement
and the largest zero-test displacement. These two tests are equivalent
to the complete list. Checking the least permitted natural input decides
feasibility, without enumerating candidate inputs.
-/
namespace Rule30.Two.Reach.Pool
open Paths (Atom)
open Ray (Table)
variable {m : Nat}

/-- Axis true means X, false means Y. -/
def project (axis pos : Bool) : Atom m → Option Int
  | .first d u => if axis && (u==pos) then some d else none
  | .second d u => if !axis && (u==pos) then some d else none
  | _ => none

def combine (pos : Bool) : Option Int → Option Int → Option Int
  | none,u | u,none => u
  | some i,some j => some (if pos then min i j else max i j)

def test (x : Nat) (pos : Bool) : Option Int → Bool
  | none => true
  | some d => decide (0<(x:Int)+d) == pos

theorem combine_ok (x : Nat) (pos : Bool) (a b : Option Int) :
    test x pos (combine pos a b)=(test x pos a && test x pos b) := by
  rw [Bool.eq_iff_iff]
  cases a <;> cases b <;> cases pos <;> simp [test,combine] <;> omega

def limit (axis pos : Bool) : List (Atom m) → Option Int
  | [] => none
  | a::w => combine pos (project axis pos a) (limit axis pos w)

def admit (axis : Bool) (x : Nat) (u : List (Atom m)) :=
  test x true (limit axis true u) && test x false (limit axis false u)

def least : Option Int → Nat
  | none => 0
  | some d => (1-d).toNat

def possible (axis : Bool) (u : List (Atom m)) :=
  admit axis (least (limit axis true u)) u

theorem possible_iff (axis : Bool) (u : List (Atom m)) :
    possible axis u=true ↔ ∃ x, admit axis x u=true := by
  constructor
  · exact fun h => ⟨_,h⟩
  rintro ⟨x,h⟩
  unfold possible admit at *
  cases a : limit axis true u <;> cases b : limit axis false u <;>
    simp [a,b,least,test] at * <;> omega

def asAtom (axis pos : Bool) : Option Int → Atom m
  | none => .one
  | some d => if axis then .first d pos else .second d pos

def bounds (axis : Bool) (u : List (Atom m)) : List (Atom m) :=
  [asAtom axis true (limit axis true u),asAtom axis false (limit axis false u)]

theorem bounds_ok (p : Table m) (x y : Nat) (axis : Bool) (u : List (Atom m)) :
    (bounds axis u).all (Paths.read p x y)=admit axis (if axis then x else y) u := by
  unfold bounds admit
  cases limit axis true u <;> cases limit axis false u <;> cases axis <;>
    simp [asAtom,Paths.read,test]

def tableOnly (p : Table m) : Atom m → Bool
  | .entry q e => Paths.lookup p q e
  | .terminal q => decide (p q=.halt)
  | _ => true

def byAxis (axis : Bool) (x : Nat) (a : Atom m) : Bool :=
  test x true (project axis true a) && test x false (project axis false a)

theorem axis_cons (axis : Bool) (x : Nat) (a : Atom m) (u : List (Atom m)) :
    admit axis x (a::u)=(byAxis axis x a && admit axis x u) := by
  simp only [admit,byAxis,limit,combine_ok]
  ac_rfl

theorem split_atom (p : Table m) (x y : Nat) (a : Atom m) :
    Paths.read p x y a=(tableOnly p a && byAxis true x a && byAxis false y a) := by
  cases a with
  | first d u | second d u => cases u <;> simp [Paths.read,tableOnly,byAxis,test,project]
  | _ => simp [Paths.read,tableOnly,byAxis,test,project]

theorem split_tests (p : Table m) (x y : Nat) (u : List (Atom m)) :
    u.all (Paths.read p x y)=(u.all (tableOnly p) && admit true x u && admit false y u) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    rw [List.all_cons,List.all_cons,split_atom,ih,axis_cons,axis_cons]
    ac_rfl

end Rule30.Two.Reach.Pool
