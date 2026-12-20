import Rule30.BobbinLogicReturnComplexityRoute

/-! A matrix compiler. Every path has the same number of phase digits
after its assignment address, regardless of which literals occur.
Only conjunction increases that number. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query
open Action (inv)
open Branch (lever)
set_option Elab.async false

def complement (n i : Nat) (u : Tape) :=
  inv (6*n+i+1) u ++ inject n i [3]

def both (n i : Nat) (u v : Tape) :=
  gate (6*n+i+2) u v (inject n i (lever 1))

def combine (n i : Nat) (all : Bool) (u v : Tape) :=
  if all then both n i u v else
  complement n (i+1) (both n i (complement n i u) (complement n i v))

def connective (all b c : Bool) := if all then b && c else b || c

variable {xs : List Bool} {n i : Nat} {u v : Tape} {b c : Bool}

theorem complement_ok (l : xs.length=n) (a : Signal (path xs i) u (bit b)) :
    Signal (path xs i) (complement n i u) (bit (!b)) := by
  subst n
  exact flip_ok a (high xs i) (by rw [path_length])

theorem both_ok (l : xs.length=n)
    (a : Signal (path xs i) u (bit b)) (z : Signal (path xs i) v (bit c)) :
    Signal (path xs (i+1)) (both n i u v) (bit (b && c)) := by
  subst n
  rw [path_next]
  exact gate_ok a z (light xs i) (by rw [path_length])

theorem combine_ok (all : Bool) (l : xs.length=n)
    (a : Signal (path xs i) u (bit b)) (z : Signal (path xs i) v (bit c)) :
    Signal (path xs (i+1)) (combine n i all u v) (bit (connective all b c)) := by
  cases all
  · rw [show connective false b c= !((!b) && (!c)) by cases b <;> cases c <;> rfl]
    exact complement_ok l (both_ok l (complement_ok l a) (complement_ok l z))
  exact both_ok l a z

inductive Matrix where
  | var : Nat → Matrix
  | truth : Matrix
  | neg : Matrix → Matrix
  | meet : Matrix → Matrix → Matrix

def Matrix.eval : Matrix → List Bool → Bool
  | .var j, ys => ys[j]?.getD false
  | .truth, _ => true
  | .neg a, ys => !(a.eval ys)
  | .meet a b, ys => a.eval ys && b.eval ys

def Matrix.height : Matrix → Nat
  | .var _ | .truth => 0
  | .neg a => a.height
  | .meet a b => max a.height b.height + 1

def Matrix.code (n : Nat) : Matrix → Nat → Tape
  | .var j, d => literal n d j
  | .truth, d => inject n d [3]
  | .neg a, d => complement n d (a.code n d)
  | .meet a b, d => both n (d-1) (a.code n (d-1)) (b.code n (d-1))

theorem Matrix.correct (e : Matrix) (ys : List Bool) (d : Nat) (l : e.height≤d) :
    Signal (path ys d) (e.code ys.length d) (bit (e.eval ys)) := by
  induction e generalizing d with
  | var j => exact literal_ok ys d j
  | truth => exact high ys d
  | neg a ih => exact complement_ok rfl (ih d l)
  | meet a b ia ib =>
    rw [height] at l
    cases d with
    | zero => omega
    | succ d =>
      exact both_ok rfl (ia d (by omega)) (ib d (by omega))

end Rule30.ForwardLoom.Bobbin.Fifo.Return.Calls.Query
