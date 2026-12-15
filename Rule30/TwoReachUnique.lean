import Rule30.TwoReachUniqueEdge

/-!
A direct five-state compiler. Every midpoint is a potential contributor.
Only one of their left segments can be true, so one linear sweep over
the candidates implements the OR. The scripts themselves have no table
entries or inputs until their literal pins are valued.
-/
namespace Rule30.Two.Reach.Unique
open Paths (Atom Place)
open Ray (Label Table State)
open Pulse.Five (Formula)

variable {m : Nat}

def build : Nat → Nat → Place m → Option (Place m) → Piece (Atom m)
  | 0,n,a,z => initial n a z
  | k+1,n,a,z =>
    if n≤1 then initial n a z else
      choose (Local.midpoints a (n/2) (n-n/2) z) fun b =>
        meet (build k (n/2) a (some b)) (build k (n-n/2) b z)

def program (q : Label m) (h : Nat) :=
  build (Local.rounds h) h (Paths.beginAt q) none

theorem build_ok (p : Table m) (x y k n : Nat) (a : Place m) (z : Option (Place m)) :
    Implements (Paths.read p x y) (build k n a z) ((Local.go k n a z).eval (Paths.read p x y)) := by
  induction k generalizing n a z with
  | zero => exact initial_ok p x y n a z
  | succ k ih =>
    rw [build,Local.go]
    split
    · exact initial_ok p x y n a z
    apply choose_formula (midpoints_distinct _ _ _ _)
    · intro c
      exact meet_ok (ih _ _ _) (ih _ _ _)
    intro c d u v
    rw [Formula.eval,Bool.and_eq_true] at u v
    exact unique u.1 v.1

theorem correct (p : Table m) (s : State m) (h : Nat) :
    Implements (Paths.read p s.x s.y) (program s.pc h)
      ((Local.formula s.pc h).eval (Paths.read p s.x s.y)) := by
  rw [program,Local.formula,(trim_spec _ _).1]
  exact build_ok _ _ _ _ _ _ _

theorem evaluate (p : Table m) (s : State m) (h : Nat) (b : Bool) :
    let v := Paths.read p s.x s.y
    let w := b::(program s.pc h .a).map (Barrington.read v)
    Feedback.Five.eval w 2=0 ↔
      ((∃ t, t≤h ∧ stopped p (iterateSource (step p) s t)) ↔ b=true) := by
  change Barrington.runPins _ (program s.pc h .a) (Feedback.Five.act b 2)=0 ↔ _
  rw [correct p s h,← Local.correct]
  cases b <;> cases (Local.formula s.pc h).eval (Paths.read p s.x s.y) <;> decide

end Rule30.Two.Reach.Unique
