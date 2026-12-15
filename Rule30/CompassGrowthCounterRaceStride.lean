import Rule30.CompassGrowthCounterRaceStrideSignal

/-!
Retiming the March machine in one inertial frame. The panel
shows each physical cell three times. At and after the X zero,
the frame slides by one third of a site west each tick. Its
local update is an exact conjugate on the valid panels.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride

def frame (z : Row) (a : Nat) : Row := fun i => z ((i+2-↑a)/3)

inductive Lane where | dock | left | right | still
  deriving DecidableEq,Repr

def carry : Lane → Nat
  | .dock => 0
  | _ => 1

def speed : Lane → Int
  | .dock => 0
  | .right => 4
  | .left => -2
  | .still => 1

def move (d : Lane) (z : Row) : Row := fun i =>
  let j := i-↑(carry d)
  localRule (z (j-3)) (z j) (z (j+3))

theorem exact (d : Lane) (z : Row) (a : Nat) :
    move d (frame z a)=frame (step z) (a+carry d) := by
  funext i
  dsimp [move,frame,step]
  congr 2 <;> omega

theorem speed_limit (d : Lane) (u : Int) (a : Nat) :
    let before := (u+2-↑a)/3
    let after := (u+speed d+2-↑(a+carry d:Nat))/3
    before-1≤after ∧ after≤before+1 := by
  cases d <;> dsimp [speed,carry] <;> omega

theorem reads (z : Row) (a : Nat) (u r j : Int) (h : u+2=3*r+↑a) :
    frame z a (u+3*j)=z (r+j) := by
  rw [frame]
  congr 1
  omega

structure Order where
  pc : March.Label
  fresh : Bool
  lane : Lane
  lag : Nat
  deriving DecidableEq,Repr

def shift (fresh : Bool) : Nat := if fresh then 11 else 0

def offset (fresh : Bool) : March.Label → Int
  | .checkY => 2
  | .checkX | .firstPut => 4
  | .collect | .put => 25
  | .east | .half => 8-↑(shift fresh)
  | _ => 0

def route (pc : March.Label) (f here bit : Bool) : Order :=
  match pc with
  | .checkY => if bit then ⟨.checkX,false,.dock,27⟩ else ⟨.stop,false,.dock,1⟩
  | .checkX => if bit then ⟨.checkY,false,.dock,831⟩ else ⟨.firstPut,false,.left,1⟩
  | .firstPut => if bit then ⟨.firstPut,false,.still,1⟩ else ⟨.collect,false,.right,262⟩
  | .collect => if bit then ⟨.west true,false,.right,25⟩ else ⟨.put,false,.right,1⟩
  | .put => if bit then ⟨.collect,false,.right,285⟩ else ⟨.put,false,.still,1⟩
  | .west b => if here then ⟨.east,true,.right,11⟩ else ⟨.wy b,f,.left,1⟩
  | .wy b => ⟨.wy2 b,f,.left,1⟩
  | .wy2 b => ⟨.west b,false,.left,March.cost b-2-shift f⟩
  | .east => if bit then ⟨.half,f,.right,1⟩ else ⟨.west false,true,.left,11⟩
  | .half => if bit then ⟨.stop,false,.still,1⟩ else ⟨.ex,f,.right,1⟩
  | .ex => ⟨.ex2,f,.right,1⟩
  | .ex2 => ⟨.east,false,.right,283-shift f⟩
  | .stop => ⟨.stop,false,.still,1⟩

def issue (pc : March.Label) (f : Bool) (u : Int) (z : Row) :=
  route pc f (decide (u=0)) (z (u+3*offset f pc))

theorem bounded (pc : March.Label) (f : Bool) (u : Int) (z : Row) :
    0<(issue pc f u z).lag ∧ (issue pc f u z).lag≤831 := by
  cases pc <;> simp [issue,route,March.cost,shift] <;> (repeat' split) <;> simp

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride
