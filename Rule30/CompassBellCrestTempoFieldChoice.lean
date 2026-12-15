import Rule30.CompassBellCrestTempoFieldPulse

/-!
For every assignment, changing only the control changes the set
of effective data sites. The comparison always has a witness among
the first three data sites. Other sites require no edits.
-/
namespace Rule30.HiddenTile.Difference.Pivot.Tempo.Field

def uses (x : Row) (j k : Int) :=
  run x 8 j ≠ run (Five.Stock.flip x (j+k)) 8 j

def bTest (a b c d e f : Bool) := choose a b c d e f ≠ choose a (!b) c d e f
def cTest (a b c d e f : Bool) := choose a b c d e f ≠ choose a b (!c) d e f
def dTest (a b c d e f : Bool) := choose a b c d e f ≠ choose a b c (!d) e f

theorem test (a b c d e f : Bool) :
    (bTest a b c d e f ↔ ¬bTest (!a) b c d e f) ∨
    (cTest a b c d e f ↔ ¬cTest (!a) b c d e f) ∨
    (dTest a b c d e f ↔ ¬dTest (!a) b c d e f) := by
  unfold bTest cTest dTest
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> decide

variable {x : Row} {j : Int}

theorem Run.alter (p : Run x j) (k : Int) (l : 0<k) :
    Run (Five.Stock.flip x (j+k)) j := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro i hi
    rw [Five.Stock.flip,if_neg (by omega),p.1.1 _ hi]
  · intro i hi
    rw [Five.Stock.flip,Five.Stock.flip,if_neg (by omega),if_neg (by omega),p.1.2 _ hi]
  rw [Five.Stock.flip,if_neg (by omega),p.2]

theorem Run.uses (p : Run x j) (k : Int) (l : 0<k) :
    Field.uses x j k ↔ write x j≠write (Five.Stock.flip x (j+k)) j := by
  rw [Field.uses,p.1.writes p.2,(p.alter k l).1.writes (p.alter k l).2]

def different (x y : Row) (j : Int) :=
  (uses x j 2 ↔ ¬uses y j 2) ∨
  (uses x j 3 ↔ ¬uses y j 3) ∨
  (uses x j 4 ↔ ¬uses y j 4)

theorem Run.dispatch (p : Run x j) : different x (Five.Stock.flip x (j+1)) j := by
  rw [different,p.uses 2 (by decide),p.uses 3 (by decide),p.uses 4 (by decide),
    p.edit.uses 2 (by decide),p.edit.uses 3 (by decide),p.edit.uses 4 (by decide)]
  simp only [write,Five.Stock.flip,Int.add_right_inj,↓reduceIte]
  exact test _ _ _ _ _ _

theorem Valid.feedback (p : Valid x j) :
    let y := run x 8
    let z := step (Five.Stock.flip (run x 7) (j-1))
    z=Five.Stock.flip y j ∧ different y z (j-1) := by
  refine ⟨p.only,?_⟩
  dsimp only
  rw [p.only]
  have h := p.1.1.restored.dispatch
  rwa [Int.sub_add_cancel] at h

end Rule30.HiddenTile.Difference.Pivot.Tempo.Field
