import Rule30.CompassGrowthCounterRaceCancelObserver

/-!
Two consecutive zero tests act on the two physical bits. Exactly
one zero stops. Two zeros enter growth, starting with an actual
increment of X. Two successful tests continue the comparison.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel
open Beacon (Control Task small)

inductive Label where
  | testY | testX (emptyY : Bool) | bonus | stop
  | grow (q : Control)
  deriving DecidableEq, Repr

def grow : Two.Instr Control → Two.Instr Label
  | .incX q => .incX (.grow q)
  | .incY q => .incY (.grow q)
  | .decX n z => .decX (.grow n) (.grow z)
  | .decY n z => .decY (.grow n) (.grow z)
  | .halt => .halt

def program : Label → Two.Instr Label
  | .testY => .decY (.testX false) (.testX true)
  | .testX p => .decX (if p then .stop else .testY) (if p then .bonus else .stop)
  | .bonus => .incX (.grow (small 0).toControl)
  | .stop => .halt
  | .grow q => grow (Beacon.table q)

abbrev State := Two.Config Label
def initial (x y : Nat) : State := ⟨.testY,x,y⟩
def other (x y : Nat) (p : Bool) : State := ⟨.testX p,x,y⟩
def done (x y : Nat) : State := ⟨.stop,x,y⟩
def bonus : State := ⟨.bonus,0,0⟩
def late (s : Task) : State := ⟨.grow s.report.pc,s.report.x,s.report.y⟩

theorem late_step (s : Task) : Two.step program (late s)=late s.onward := by
  simp only [late,←s.step,Two.step,program]
  cases Beacon.table s.report.pc <;> simp only [grow] <;> try split <;> rfl

theorem live (s : Task) : ¬Two.stopped program (late s) := by
  have e := s.live
  rw [Two.stopped] at *
  rw [late]
  change grow (Beacon.table s.report.pc)≠Two.Instr.halt
  cases f : Beacon.table s.report.pc <;> simp [grow]
  exact e f

def branchY (x y : Nat) (z : Row) := other x (y-1) (yZero z)
def branchX (x y : Nat) (z : Row) : State :=
  if xZero z then (if z 13 then bonus else done 0 y)
  else if z 13 then done (x-1) y else initial (x-1) y

variable {x y i : Nat}

theorem chooseY (a : i≤x) (b : i≤y) :
    branchY (x-i) (y-i) (sampleY x y i)=Two.step program (initial (x-i) (y-i)) := by
  rw [branchY,(yGate a b).1]
  by_cases e : i=y
  · subst i;simp [other,Two.step,initial,program]
  simp [e,other,Two.step,initial,program,show y-i≠0 by omega]

theorem chooseX (a : i≤x) (b : i≤y) :
    branchX (x-i) (y-i-1) (observed x y i)=
      Two.step program (other (x-i) (y-i-1) (decide (i=y))) := by
  rw [branchX,(xGate a b).1,(over a b).2]
  by_cases e : i=x
  · subst i
    by_cases g : x=y
    · subst y;simp [bonus,other,Two.step,program]
    simp [g,done,other,Two.step,program]
  rw [decide_eq_false e,if_neg (by decide)]
  simp only [other,Two.step,program,if_neg (show x-i≠0 by omega)]
  cases decide (i=y) <;> rfl

theorem afterBonus : Two.step program bonus=late (small 1) := rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel
