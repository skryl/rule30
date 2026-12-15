import Rule30.DoubleRelayFoldRead

/-!
Finite representatives for the current instruction. A complete Y
group has four positive exits. A positive X unit must distinguish
its last available credit. Nothing else about large amounts affects
the next label or the zero test within the block.
-/
namespace Rule30.Two.Feedback.Five.Watch.Fold

def flag (s : State) : Option Bool :=
  match table s.pc with
  | .decX _ _ => some (decide (s.x=0))
  | .decY _ _ => some (decide (s.y=0))
  | _ => none

def dispatch (s : State) := (s.pc,flag s,(step table s).pc)

namespace Part

def tiny : Part → Part
  | .debit _ 0 b => .debit 0 0 b
  | .debit _ (_+1) _ => .debit 0 1 false
  | .credit 0 _ => .credit 0 0
  | .credit (_+1) _ => .credit 1 0
  | .finish => .finish

variable {k : Part} {i : Nat}

private theorem motion (a y i : Nat) (l : i<5) :
    dispatch (iterateSource (step table) (begin a (y+4)) i)=
      dispatch (iterateSource (step table) (begin 0 4) i) := by
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
    simp [dispatch,flag,iterateSource,step,table,begin]

theorem equivalent (e : i<k.steps) (q : Bool) :
    dispatch (k.tiny.during q i)=dispatch (k.during q i) := by
  cases k with
  | finish => rfl
  | credit r h =>
    change i<5 at e
    cases r <;>
      rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
      simp [tiny,during,start,dispatch,flag,iterateSource,step,table]
  | debit a n b =>
    change i<5 at e
    cases n with
    | zero =>
      rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;>
        cases b <;> cases q <;> rfl
    | succ n =>
      rw [tiny,during,during,start,start,
        show sum (sum 1 false) q=q.toNat+4 by simp [sum];omega,
        show sum (sum (n+1) b) q=sum (sum n b) q+4 by unfold sum;omega,
        motion _ _ i e,motion _ (sum (sum n b) q) i e]

end Part
end Rule30.Two.Feedback.Five.Watch.Fold
