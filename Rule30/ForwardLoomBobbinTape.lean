import Rule30.ForwardLoomBobbin

/-! Decode an entire FIFO from a pass index and the current
register. New P records join the rear behind all older symbols. -/
namespace Rule30.ForwardLoom.Bobbin
open HiddenTile.Ivy.Fifo (Word)

inductive Mode where
  | x | y | w | z | f | g | h | d | e
  deriving DecidableEq, Repr

inductive Task where
  | wait | wrap | drain
  deriving DecidableEq, Repr

def caps (d j : Nat) := copies P (pads d-j)
def tape (d j : Nat) : Mode → Word
  | .x => caps d j ++ X ++ copies P j
  | .y => caps d j ++ Y ++ copies P j
  | .w => caps d j ++ W ++ copies P j
  | .z => caps d j ++ Z ++ copies P j
  | .f => caps d j ++ X ++ [false] ++ copies P j
  | .g => copies X (pads d-j) ++ B ++ [false] ++ copies Y j
  | .h => copies B (pads d-j) ++ [false,false] ++ zeros j
  | .d => zeros (5*(d+1-j))
  | .e => []

def seed (d : Nat) := tape d 0

def cycle : Mode → Mode
  | .x => .y
  | .y => .x
  | .w => .z
  | .z => .f
  | .f => .g
  | .g => .h
  | .h => .d
  | .d => .e
  | .e => .e

def action : Task → Mode → Mode
  | .wait,i => i
  | .wrap,i => cycle i
  | .drain,i => if i=.d then .e else i

def task (d j : Nat) : Task := if j=pads d then .wrap else if j=d then .drain else .wait
def op (d k : Nat) := task d (k%span d)
def track (d : Nat) (i : Mode) : Nat → Mode
  | 0 => i
  | k+1 => action (op d k) (track d i k)

def Safe (d j : Nat) (i : Mode) := j<span d ∧ (i=.d → j≤d)

theorem safeStart (d : Nat) (i : Mode) : Safe d 0 i :=
  ⟨by unfold span;omega,fun _ => Nat.zero_le d⟩

theorem modNext (d k : Nat) : (k+1)%span d =
    if k%span d=pads d then 0 else k%span d+1 := by
  have a := Nat.mod_lt k (show 0<span d by unfold span;omega)
  rw [←Nat.mod_add_mod]
  split
  · rename_i h
    rw [h,←show span d=pads d+1 by rfl,Nat.mod_self]
  apply Nat.mod_eq_of_lt
  unfold span at *
  omega

theorem safe (d : Nat) (i : Mode) (k : Nat) :
    Safe d (k%span d) (track d i k) := by
  induction k with
  | zero => rw [Nat.zero_mod,track];exact safeStart _ _
  | succ k ih =>
    refine ⟨Nat.mod_lt _ (by unfold span;omega),?_⟩
    rw [track,op,task,modNext]
    split
    · omega
    split
    · cases (track d i k) <;> simp [action]
    intro z
    have := ih.2 z
    omega

variable {d j : Nat} {i : Mode}

theorem ordinary (a : i≠.d) (l : j<pads d) :
    consume (tape d j i)=tape d (j+1) i := by
  have e : pads d-j=pads d-(j+1)+1 := by omega
  cases i <;> try contradiction
  all_goals simp only [tape,caps,e,copies.back P j,copies.back Y j,zeros.next j]
  all_goals try simp only [copies,List.append_assoc,popP,popX,popB]
  all_goals try rfl

end Rule30.ForwardLoom.Bobbin
