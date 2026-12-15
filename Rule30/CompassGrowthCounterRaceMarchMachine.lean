import Rule30.CompassGrowthCounterRaceMarchDistance

/-!
One fixed ordinary two-register program. The paired comparison
moves the unmatched units into X. A west leg doubles X into Y.
An east leg visits Y in pairs and halts on a lone final unit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.March

inductive Label where
  | checkY | checkX | firstPut | collect | put
  | west (first : Bool) | wy (first : Bool) | wy2 (first : Bool)
  | east | half | ex | ex2 | stop
  deriving DecidableEq, Repr

def program : Label → Two.Instr Label
  | .checkY => .decY .checkX .stop
  | .checkX => .decX .checkY .firstPut
  | .firstPut => .incX .collect
  | .collect => .decY .put (.west true)
  | .put => .incX .collect
  | .west f => .decX (.wy f) .east
  | .wy f => .incY (.wy2 f)
  | .wy2 f => .incY (.west f)
  | .east => .decY .half (.west false)
  | .half => .decY .ex .stop
  | .ex => .incX .ex2
  | .ex2 => .incX .east
  | .stop => .halt

abbrev State := Two.Config Label
abbrev single := Two.step program
abbrev done := Two.stopped program

def start (x y : Nat) : State := ⟨.checkY,x,y⟩
def down (x y i : Nat) := start (x-i) (y-i)
def second (x y i : Nat) : State := ⟨.checkX,x-i,y-i-1⟩
def unit (q : Nat) : State := ⟨.firstPut,0,q-1⟩
def collect (q i : Nat) : State := ⟨.collect,i,q-i⟩
def put (q i : Nat) : State := ⟨.put,i,q-i-1⟩
def westAt (f : Bool) (q i : Nat) : State := ⟨.west f,units f q-i,2*i⟩
def wy (f : Bool) (q i : Nat) : State := ⟨.wy f,units f q-i-1,2*i⟩
def wy2 (f : Bool) (q i : Nat) : State := ⟨.wy2 f,units f q-i-1,2*i+1⟩
def eastAt (q i : Nat) : State := ⟨.east,2*i,2*(q-i)⟩
def half (q i : Nat) : State := ⟨.half,2*i,2*(q-i)-1⟩
def ex (q i : Nat) : State := ⟨.ex,2*i,2*(q-i)-2⟩
def ex2 (q i : Nat) : State := ⟨.ex2,2*i+1,2*(q-i)-2⟩
def halt (x : Nat) : State := ⟨.stop,x,0⟩

variable {x y q i : Nat} {f : Bool}

theorem paidY (x : Nat) (b : i<y) : single (down x y i)=second x y i := by
  simp [single,Two.step,down,start,program,second,Nat.sub_ne_zero_of_lt b]

theorem stopY (x y : Nat) : single (down x y y)=halt (x-y) := by
  simp [single,Two.step,down,start,program,halt]

theorem paidX (y : Nat) (a : i<x) : single (second x y i)=down x y (i+1) := by
  simp [single,Two.step,down,start,program,second,Nat.sub_ne_zero_of_lt a,Nat.sub_sub]

theorem endX (x y : Nat) : single (second x y x)=unit (y-x) := by
  simp [single,Two.step,second,program,unit]

theorem firstPut (q : Nat) : single (unit q)=collect q 1 := rfl

theorem debit_step (h : i<q) : single (collect q i)=put q i := by
  simp [single,Two.step,program,collect,put,Nat.sub_ne_zero_of_lt h]

theorem put_step (q i : Nat) : single (put q i)=collect q (i+1) := by
  simp [single,Two.step,program,put,collect,Nat.sub_sub]

theorem beginWest (q : Nat) : single (collect q q)=westAt true q 0 := by
  simp [single,Two.step,program,collect,westAt,units]

theorem decrement (l : i<units f q) : single (westAt f q i)=wy f q i := by
  simp [single,Two.step,program,westAt,wy,Nat.sub_ne_zero_of_lt l]

theorem grantY (f : Bool) (q i : Nat) : single (wy f q i)=wy2 f q i := rfl
theorem grantY2 (f : Bool) (q i : Nat) : single (wy2 f q i)=westAt f q (i+1) := by
  simp [single,Two.step,program,wy2,westAt,Nat.sub_sub,Nat.mul_add,Nat.add_assoc]

theorem beginEast (f : Bool) (q : Nat) :
    single (westAt f q (units f q))=eastAt (units f q) 0 := by
  simp [single,Two.step,program,westAt,eastAt]

theorem takeOne (l : i<q) : single (eastAt q i)=half q i := by
  simp [single,Two.step,program,eastAt,half,show 2*(q-i)≠0 by omega]

theorem takeTwo (l : i<q) : single (half q i)=ex q i := by
  simp [single,Two.step,program,half,ex,show 2*(q-i)-1≠0 by omega,Nat.sub_sub]

theorem grantX (q i : Nat) : single (ex q i)=ex2 q i := rfl

theorem grantX2 (q i : Nat) : single (ex2 q i)=eastAt q (i+1) := by
  simp [single,Two.step,program,ex2,eastAt,Nat.mul_add,Nat.add_assoc]
  omega

theorem again (q : Nat) : single (eastAt q q)=westAt false q 0 := by
  simp [single,Two.step,program,eastAt,westAt,units]

theorem live (c : State) : done c ↔ c.pc=.stop := by
  unfold done Two.stopped
  cases c.pc <;> simp [program]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.March
