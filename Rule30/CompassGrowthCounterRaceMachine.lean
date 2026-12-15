import Rule30.CompassGrowthCounterRacePins

/-!
Test Y first, then X. When X empties first, refund the spare
unit of Y and feed exactly the surplus into the recurring triple
transfer. Halting uses the ordinary stationary detector.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
open Beacon (Control Task large)
open Stop (detector)

inductive Label where
  | testY | testX | refund | stop
  | grow (q : Control)
  deriving DecidableEq, Repr

def grow : Two.Instr Control → Two.Instr Label
  | .incX q => .incX (.grow q)
  | .incY q => .incY (.grow q)
  | .decX n z => .decX (.grow n) (.grow z)
  | .decY n z => .decY (.grow n) (.grow z)
  | .halt => .halt

def program : Label → Two.Instr Label
  | .testY => .decY .testX .stop
  | .testX => .decX .testY .refund
  | .refund => .incY (.grow (large 0).toControl)
  | .stop => .halt
  | .grow q => grow (Beacon.table q)

abbrev State := Two.Config Label
def initial (x y : Nat) : State := ⟨.testY,x,y⟩
def other (x y : Nat) : State := ⟨.testX,x,y⟩
def refund (y : Nat) : State := ⟨.refund,0,y⟩
def done (x : Nat) : State := ⟨.stop,x,0⟩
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

theorem afterY {x y i : Nat} (b : i<y) :
    Two.step program (initial (x-i) (y-i))=other (x-i) (y-i-1) := by
  simp [Two.step,initial,program,other,Nat.ne_of_gt (show 0<y-i by omega)]

theorem afterX {x y i : Nat} (a : i<x) :
    Two.step program (other (x-i) (y-i-1))=initial (x-(i+1)) (y-(i+1)) := by
  simp [Two.step,other,program,initial,Nat.ne_of_gt (show 0<x-i by omega),Nat.sub_sub]

theorem afterRefund {x y : Nat} (h : x<y) :
    Two.step program (refund (y-x-1))=late (large (y-x)) := by
  rw [Two.step,refund,program]
  change (⟨_,0,y-x-1+1⟩ : State)=_
  rw [show y-x-1+1=y-x by omega]
  rfl

theorem entry {x y : Nat} (h : x<y) :
    Beacon.VisitAt 0 (large (y-x)) (run (seed x y) (change x+9)) :=
  ⟨_,9,armed h,rfl,run_add _ _ _⟩

inductive Rel : State → Row → Prop where
  | beginAt (x y i : Nat) (a : i≤x) (b : i≤y) :
      Rel (initial (x-i) (y-i)) (run (seed x y) (286*i))
  | second (x y i : Nat) (a : i≤x) (b : i<y) :
      Rel (other (x-i) (y-i-1)) (run (seed x y) (286*i+26))
  | pay (x y : Nat) (h : x<y) :
      Rel (refund (y-x-1)) (run (seed x y) (change x))
  | growth (s : Task) (z : Row) (h : Beacon.VisitAt 0 s z) : Rel (late s) z
  | endAt (x y : Nat) (h : y≤x) :
      Rel (done (x-y)) (run (seed x y) (due y))

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race
