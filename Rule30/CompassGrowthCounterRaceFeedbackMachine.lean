import Rule30.CompassGrowthCounterRaceFeedbackRead

/-!
An ordinary finite control for each P. Compare X with P by P+1
DEC X instructions. Upon equality drain Y in a thirteen-state
cycle. Six zero exits halt. The remaining exits execute INC X
and enter unbounded alternating transfers.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback
open Beacon (Control Task small)

inductive Label (p : Nat) where
  | check (i : Fin (p+1))
  | drain (r : Fin 13)
  | bonus | stop
  | grow (q : Control)
  deriving DecidableEq, Repr

def grow {p : Nat} : Two.Instr Control → Two.Instr (Label p)
  | .incX q => .incX (.grow q)
  | .incY q => .incY (.grow q)
  | .decX n z => .decX (.grow n) (.grow z)
  | .decY n z => .decY (.grow n) (.grow z)
  | .halt => .halt


def idx (p i : Nat) : Fin (p+1) := ⟨min i p,by omega⟩

def haltAt (r : Fin 13) : Bool := decide (r.val=0 ∨ r.val=1 ∨ r.val=3 ∨
  r.val=5 ∨ r.val=9 ∨ r.val=10)

theorem flags (r : Fin 13) : haltAt r=send r := by decide +revert +kernel

def program (p : Nat) : Label p → Two.Instr (Label p)
  | .check i => .decX (if i.val=p then .stop else .check (idx p (i.val+1)))
      (if i.val=p then .drain (phase 0) else .stop)
  | .drain r => .decY (.drain (advance r)) (if haltAt r then .stop else .bonus)
  | .bonus => .incX (.grow (small 0).toControl)
  | .stop => .halt
  | .grow q => grow (Beacon.table q)

abbrev State (p : Nat) := Two.Config (Label p)
def test (p i x y : Nat) : State p := ⟨.check (idx p i),x,y⟩
def drain (p i y : Nat) : State p := ⟨.drain (phase i),0,y⟩
def done (p x y : Nat) : State p := ⟨.stop,x,y⟩
def bonus (p : Nat) : State p := ⟨.bonus,0,0⟩
def late (p : Nat) (s : Task) : State p := ⟨.grow s.report.pc,s.report.x,s.report.y⟩

variable (p : Nat)

theorem late_step (s : Task) : Two.step (program p) (late p s)=late p s.onward := by
  simp only [late,←s.step,Two.step,program]
  cases Beacon.table s.report.pc <;> simp only [grow] <;> try split <;> rfl

theorem live (s : Task) : ¬Two.stopped (program p) (late p s) := by
  have e := s.live
  rw [Two.stopped] at *
  rw [late]
  change grow (p:=p) (Beacon.table s.report.pc)≠Two.Instr.halt
  cases f : Beacon.table s.report.pc <;> simp [grow]
  exact e f

theorem afterBonus : Two.step (program p) (bonus p)=late p (small 1) := rfl

def branchX (i x y : Nat) (z : Row) : State p :=
  if z 13 then (if step z 7 then drain p 0 y else done p 0 y)
  else if step z 7 then done p (x-1) y else test p (i+1) (x-1) y

def branchY (i y : Nat) (z : Row) : State p :=
  if zero z then (if stop z then done p 0 0 else bonus p)
  else drain p (i+1) (y-1)

variable {p x y i : Nat}

theorem chooseX (a : i≤p) (b : i≤x) :
    branchX p i (x-i) y (run (board p x y) (meet i))=
      Two.step (program p) (test p i (x-i) y) := by
  have f := compareRead (y:=y) a b
  have v : (idx p i).val=i := Nat.min_eq_left a
  rw [branchX,f.1,f.2.1]
  simp only [Two.step,test,program,v]
  by_cases e : i=x
  · subst i
    simp [drain,done]
    split <;> rfl
  simp [e,done,show x-i≠0 by omega]
  split <;> rfl

theorem chooseY (p : Nat) (a : i≤y) :
    branchY p i (y-i) (sample p y i)=Two.step (program p) (drain p i (y-i)) := by
  have f := raw p y a
  rw [branchY,f.1]
  simp only [Two.step,drain,program,flags]
  by_cases e : i=y
  · rw [decide_eq_true e,if_pos rfl,(f.2.2 e).1]
    subst i
    rw [Nat.sub_self,if_pos rfl]
    split <;> rfl
  rw [decide_eq_false e,if_neg (by decide),if_neg (by omega),next]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback
