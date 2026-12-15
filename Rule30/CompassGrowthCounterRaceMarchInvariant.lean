import Rule30.CompassGrowthCounterRaceMarchStation

/-!
Instruction states and their actual local observer positions.
The last two nonhalting constructors also cover intervention
runs. At an eastern endpoint, the same place and PC with a
single extra Y unit are realized by one changed raw bit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.March
open Beacon (press Marker)
open Stop (detector)

def injection (q : Nat) : State := ⟨.east,2*q,1⟩
def remainder (q : Nat) : State := ⟨.half,2*q,0⟩

inductive At : State → Place → Row → Prop
  | y {x y i : Nat} (a : i≤x) (b : i≤y) :
      At (down x y i) dock (run (physical x y) (testY i))
  | x {x y i : Nat} (a : i≤x) (b : i<y) :
      At (second x y i) dock (run (physical x y) (testX i))
  | first {x y : Nat} (h : x<y) :
      At (unit (y-x)) (outward 1) (run (physical x y) (testX x+1))
  | collect {x y i : Nat} (a : 0<i) (b : x+i≤y) :
      At (collect (y-x) i) (outward (offset i)) (run (physical x y) (scan x i))
  | put {x y i : Nat} (a : 0<i) (b : x+i<y) :
      At (put (y-x) i) (outward (offset i+1)) (run (physical x y) (scan x i+1))
  | west {f : Bool} {q i : Nat} {z : Row} (a : Ready z 2) (h : 0<q) (l : i≤units f q) :
      At (westAt f q i) (west f q (spent f i)) (run z (spent f i))
  | wy {f : Bool} {q i : Nat} {z : Row} (a : Ready z 2) (h : 0<q) (l : i<units f q) :
      At (wy f q i) (west f q (spent f i+1)) (run z (spent f i+1))
  | wy2 {f : Bool} {q i : Nat} {z : Row} (a : Ready z 2) (h : 0<q) (l : i<units f q) :
      At (wy2 f q i) (west f q (spent f i+2)) (run z (spent f i+2))
  | east {q i : Nat} {z : Row} (a : Ready z 0) (h : 0<q) (l : i≤q) :
      At (eastAt q i) (east q (286*i)) (run z (286*i))
  | half {q i : Nat} {z : Row} (a : Ready z 0) (h : 0<q) (l : i<q) :
      At (half q i) (east q (286*i+1)) (run z (286*i+1))
  | ex {q i : Nat} {z : Row} (a : Ready z 0) (h : 0<q) (l : i<q) :
      At (ex q i) (east q (286*i+2)) (run z (286*i+2))
  | ex2 {q i : Nat} {z : Row} (a : Ready z 0) (h : 0<q) (l : i<q) :
      At (ex2 q i) (east q (286*i+3)) (run z (286*i+3))
  | inject {q : Nat} {z : Row} (a : Marker z 0) :
      At (injection q) (east q (286*q)) (press z 0)
  | remainder {q : Nat} {z : Row} (a : Marker z 0) :
      At (remainder q) (east q (286*q+1)) (step (press z 0))
  | stop {x : Nat} {f : Place} {z : Row} (a : detector.eventually z) : At (halt x) f z

def Advances (c : State) (f : Place) (z : Row) : Prop :=
  ∃ (k : Nat) (f' : Place),Follows c.pc f z (single c).pc f' k ∧
    At (single c) f' (run z k) ∧ ∀ u<k,¬detector.fires (run z u)

theorem begins (x y : Nat) :
    At (start x y) dock (run (physical x y) 25) :=
  .y (i:=0) (Nat.zero_le _) (Nat.zero_le _)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.March
