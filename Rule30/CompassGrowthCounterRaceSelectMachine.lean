import Rule30.CompassGrowthCounterRaceSelectWire

/-!
One table, two live exits. X first gives the refund and a fast
Y to X transfer. Y first can halt or increment the residue of X
and enter the slow X to Y transfer. Its selector is the actual
terminal of the upper line.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select
open Beacon (Control Task small large)

inductive Label where
  | testY (p : Bool)
  | testX (p : Bool)
  | bonus | refund | stop
  | grow (q : Control)
  deriving DecidableEq, Repr

def grow : Two.Instr Control → Two.Instr Label
  | .incX q => .incX (.grow q)
  | .incY q => .incY (.grow q)
  | .decX n z => .decX (.grow n) (.grow z)
  | .decY n z => .decY (.grow n) (.grow z)
  | .halt => .halt

def program : Label → Two.Instr Label
  | .testY p => .decY (.testX (!p)) (if p then .bonus else .stop)
  | .testX p => .decX (.testY p) .refund
  | .bonus => .incX (.grow (small 0).toControl)
  | .refund => .incY (.grow (large 0).toControl)
  | .stop => .halt
  | .grow q => grow (Beacon.table q)

abbrev State := Two.Config Label
def initial (x y : Nat) (p : Bool) : State := ⟨.testY p,x,y⟩
def other (x y : Nat) (p : Bool) : State := ⟨.testX p,x,y⟩
def pay (y : Nat) : State := ⟨.refund,0,y⟩
def finish (x : Nat) (p : Bool) : State := ⟨if p then .bonus else .stop,x,0⟩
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

def branchY (x y i : Nat) (z : Row) : State :=
  if yOut i z then other (x-i) (y-i-1) (step z (wire y i-1))
  else finish (x-i) (z (wire y i))

def branchX (x y i : Nat) (z : Row) : State :=
  if xOut i z then pay (y-i-1) else initial (x-i-1) (y-i-1) (z (wire y i-1))

variable {x y i : Nat} (b : Bool)

theorem chooseY (a : i≤x) (g : i≤y) :
    branchY x y i (rowY x y b i)=Two.step program (initial (x-i) (y-i) (spin b i)) ∧
    branchY x y i (rowY x y b i)=
      if i=y then finish (x-i) (spin b i) else other (x-i) (y-i-1) (spin b (i+1)) := by
  have h : yOut i (rowY x y b i)=decide (i≠y) := (yWrite a g b).1
  rw [branchY,h]
  by_cases e : i=y
  · subst i
    simp [carry a (Nat.le_refl _) b,Two.step,program,initial,finish]
  have f : i<y := by omega
  have k := (toggled a f b).2.2.2
  rw [decide_eq_true e,if_pos rfl,k,if_neg e]
  simp [Two.step,initial,program,other,spin,show y-i≠0 by omega]

theorem chooseX (a : i≤x) (g : i<y) :
    branchX x y i (rowX x y b i)=Two.step program (other (x-i) (y-i-1) (spin b (i+1))) ∧
    branchX x y i (rowX x y b i)=
      if i=x then pay (y-i-1) else initial (x-(i+1)) (y-(i+1)) (spin b (i+1)) := by
  have h : xOut i (rowX x y b i)=decide (i=x) := (xRead a g b).2.1
  have k : rowX x y b i (wire y i-1)=spin b (i+1) := (toggled a g b).2.2.2
  rw [branchX,h,k]
  by_cases e : i=x
  · subst i
    simp [Two.step,other,program,pay]
  simp [e,Two.step,other,program,initial,show x-i≠0 by omega,Nat.sub_sub]

theorem endY (x : Nat) :
    Two.step program (finish x true)=late (small (x+1)) := rfl

theorem endX (l : x<y) :
    Two.step program (pay (y-x-1))=late (large (y-x)) := by
  rw [pay,Two.step,program]
  change (⟨_,0,y-x-1+1⟩ : State)=_
  rw [show y-x-1+1=y-x by omega]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select
