import Rule30.CompassGrowthCounterRaceDualRead

/-!
An ordinary two-register instruction table. After a high Y zero,
the machine really decrements X until it reaches the second test.
All reads on this drain loop use the same physical five cells.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Dual
open Beacon (Control Task small large)
open Select (spin)

inductive Label where
  | testY (p : Bool) (r : Fin 13)
  | testX (p : Bool) (r : Fin 13)
  | drain (r : Fin 13)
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
  | .testY p r => .decY (.testX (!p) r) (if p then .drain r else .stop)
  | .testX p r => .decX (.testY p (advance r)) (if out r then .refund else .stop)
  | .drain r => .decX (.drain (advance r)) (if out r then .bonus else .stop)
  | .bonus => .incX (.grow (small 0).toControl)
  | .refund => .incY (.grow (large 0).toControl)
  | .stop => .halt
  | .grow q => grow (Beacon.table q)

abbrev State := Two.Config Label
def start (i x y : Nat) (p : Bool) : State := ⟨.testY p (phase i),x,y⟩
def initial (x y : Nat) (p : Bool) := start 0 x y p
def other (i x y : Nat) (p : Bool) : State := ⟨.testX p (phase i),x,y⟩
def drain (i x : Nat) : State := ⟨.drain (phase i),x,0⟩
def stop (x y : Nat) : State := ⟨.stop,x,y⟩
def pay (y : Nat) (p : Bool) : State := ⟨if p then .refund else .stop,0,y⟩
def bonus (p : Bool) : State := ⟨if p then .bonus else .stop,0,0⟩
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

def branchY (x y i : Nat) (p : Bool) (z : Row) : State :=
  if yPulse z then stop (x-i) 0 else if yShield i z then drain i (x-i)
  else other i (x-i) (y-i-1) (!p)

def branchX (x y i : Nat) (p : Bool) (z : Row) : State :=
  if xZero z then pay (y-i-1) (xNext z)
  else start (i+1) (x-(i+1)) (y-(i+1)) p

def branchD (x i : Nat) (z : Row) : State :=
  if xZero z then bonus (xNext z) else drain (i+1) (x-(i+1))

variable {x y i : Nat} {b : Bool}

theorem chooseY (a : i≤x) (g : i≤y) (b : Bool) :
    branchY x y i (spin b i) (rowY x y b i)=Two.step program (start i (x-i) (y-i) (spin b i)) ∧
    branchY x y i (spin b i) (rowY x y b i)=
      if i=y then (if spin b i then drain i (x-i) else stop (x-i) 0)
      else other i (x-i) (y-i-1) (spin b (i+1)) := by
  rw [branchY,pulse a g b]
  by_cases e : i=y
  · subst i
    cases h : spin b y
    · simp [Two.step,start,program,stop]
    simp [awake a h,Two.step,start,program,drain]
  simp [e,asleep a (show i<y by omega) b,Two.step,start,program,other,spin,
    show y-i≠0 by omega]

theorem chooseX (a : i≤x) (g : i<y) (b : Bool) :
    let p := spin b (i+1)
    branchX x y i p (rowX x y b i)=Two.step program (other i (x-i) (y-i-1) p) ∧
    branchX x y i p (rowX x y b i)=
      if i=x then pay (y-i-1) (out (phase i)) else start (i+1) (x-(i+1)) (y-(i+1)) p := by
  obtain ⟨h,k⟩ := writeX (b:=b) a (.inl g)
  dsimp only
  rw [branchX,h,k]
  by_cases e : i=x
  · subst i
    simp [Two.step,other,program,pay]
  simp [e,Two.step,other,program,start,advance_phase,show x-i≠0 by omega,Nat.sub_sub]

theorem chooseD (a : i≤x) (h : spin b y=true) :
    branchD x i (rowX x y b i)=Two.step program (drain i (x-i)) ∧
    branchD x i (rowX x y b i)=
      if i=x then bonus (out (phase i)) else drain (i+1) (x-(i+1)) := by
  obtain ⟨u,k⟩ := writeX a (.inr h)
  rw [branchD,u,k]
  by_cases e : i=x
  · subst i
    simp [Two.step,drain,program,bonus]
  simp [e,Two.step,drain,program,advance_phase,show x-i≠0 by omega,Nat.sub_sub]

theorem endD : Two.step program (bonus true)=late (small 1) := rfl

theorem endX (l : x<y) :
    Two.step program (pay (y-x-1) true)=late (large (y-x)) := by
  rw [pay,Two.step,if_pos rfl,program]
  change (⟨_,0,y-x-1+1⟩ : State)=_
  rw [show y-x-1+1=y-x by omega]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Dual
