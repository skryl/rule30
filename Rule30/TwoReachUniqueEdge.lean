import Rule30.TwoReachUniqueGrid
import Rule30.TwoReachUniqueGates

/-!
Use disjoint products for the seven possible moves and for destination
labels. Omit incompatible displacements entirely, and omit the constant
true gate on moves which do not test a counter.
-/
namespace Rule30.Two.Reach.Unique
open Paths (Atom Place Move)
open Ray (Label Table)
open Pulse.Five (Formula)

variable {m : Nat}

def edge (a : Place m) (q : Label m) (d : Move) : Piece (Atom m) :=
  let e := bit (Atom.entry a.pc (d,q))
  if Paths.flag a d=.one then e else meet e (bit (Paths.flag a d))

def possible (a b : Place m) (d : Move) : Piece (Atom m) :=
  if Paths.shift a (d,b.pc)=b then edge a b.pc d else const false

def exactStep (a b : Place m) := choose Paths.moves (possible a b)
def labelStep (a : Place m) (q : Label m) := choose Paths.moves (edge a q)
def accepting (a : Place m) :=
  choose (Paths.labels m) fun q => meet (labelStep a q) (bit (Atom.terminal q))

def initial (n : Nat) (a : Place m) : Option (Place m) → Piece (Atom m)
  | none => if n=0 then bit (.terminal a.pc) else accepting a
  | some z => if n=0 then const (decide (a=z)) else exactStep a z

variable (p : Table m) (x y : Nat)

private theorem edge_ok (a : Place m) (q : Label m) (d : Move) :
    Implements (Paths.read p x y) (edge a q d)
      (Paths.lookup p a.pc (d,q) && Paths.read p x y (Paths.flag a d)) := by
  unfold edge
  dsimp only
  split
  next e =>
    rw [e,Paths.read,Bool.and_true]
    exact bit_ok _ (Atom.entry a.pc (d,q))
  exact meet_ok (bit_ok _ (Atom.entry a.pc (d,q))) (bit_ok _ _)

private theorem possible_ok (a b : Place m) (d : Move) :
    Implements (Paths.read p x y) (possible a b d) ((arc a b d).eval (Paths.read p x y)) := by
  by_cases h : Paths.shift a (d,b.pc)=b
  · simp only [possible,arc,if_pos h,Formula.eval]
    exact edge_ok p x y a b.pc d
  simp only [possible,arc,if_neg h,Formula.eval]
  exact const_ok _ _

theorem exactStep_ok (a b : Place m) :
    Implements (Paths.read p x y) (exactStep a b) ((adjacent a b).eval (Paths.read p x y)) := by
  apply choose_formula (by decide : Paths.moves.Nodup) (possible_ok p x y a b)
  intro d e u v
  have f := ((arc_iff _ _ _ _ _ _).mp u).2
  have g := ((arc_iff _ _ _ _ _ _).mp v).2
  exact congrArg Prod.fst (f.trans g.symm)

theorem labelStep_ok (a : Place m) (q : Label m) :
    Implements (Paths.read p x y) (labelStep a q) ((Local.nextLabel a q).eval (Paths.read p x y)) := by
  unfold labelStep Local.nextLabel
  apply choose_formula (by decide : Paths.moves.Nodup)
  · exact edge_ok p x y a q
  intro d e u v
  rw [Formula.eval,Bool.and_eq_true] at u v
  have f := (edge_iff p x y a (d,q)).mp u
  have g := (edge_iff p x y a (e,q)).mp v
  exact congrArg Prod.fst (f.trans g.symm)

theorem accepting_ok (a : Place m) :
    Implements (Paths.read p x y) (accepting a) ((Local.haltNext a).eval (Paths.read p x y)) := by
  unfold accepting Local.haltNext
  apply choose_formula (labels_distinct m)
  · intro q
    exact meet_ok (labelStep_ok p x y a q) (bit_ok _ _)
  intro d e u v
  rw [Formula.eval,Bool.and_eq_true] at u v
  exact (nextLabel_iff u.1).trans (nextLabel_iff v.1).symm

theorem initial_ok (n : Nat) (a : Place m) (z : Option (Place m)) :
    Implements (Paths.read p x y) (initial n a z) ((Local.base n a z).eval (Paths.read p x y)) := by
  cases z with
  | none =>
    rw [initial,Local.base]
    split
    · exact bit_ok _ _
    exact accepting_ok p x y a
  | some b =>
    rw [initial,Local.base,short]
    split
    · split
      next h => rw [decide_eq_true h];exact const_ok _ _
      next h => rw [decide_eq_false h];exact const_ok _ _
    exact exactStep_ok p x y a b

end Rule30.Two.Reach.Unique
