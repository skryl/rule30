import Rule30.CompassGrowthCounterRatesAlternating

/-!
The only input fields are the initial label and the binary natural
amounts. The selector is kept out of the entire control stream.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates
open Pulse (Word)
open Stop (detector)

def input (x y : Nat) (b : Bool) := b::Growth.input x y

def unpack : Word → List Pins × Bool
  | [] => ([],false)
  | b::w =>
    let m := Growth.operands w
    (script m.1 m.2,b)

def code := Line.encode unpack

variable (x y : Nat) (b : Bool)

theorem parsed : unpack (input x y b)=(script x y,b) := by
  simp [input,unpack,Growth.input,Growth.operands,Pulse.parsed,Tally.digits_eq]

theorem prepared : code.row (input x y b)=row x y b := by
  rw [code,encoded,parsed];rfl

theorem single (v : Bool) :
    code.row (input x y v)=Growth.replace (code.row (input x y b)) (site (count x y) 0) v := by
  rw [prepared,prepared,row,row,isolated _ b v,(geometry _).1,site,Int.natCast_zero,Int.sub_zero]
  rfl

theorem size : (code.data (input x y b)).length=8+105*count x y := by
  simp [code,Line.encode,parsed,count]

theorem bound : (code.data (input x y b)).length≤8+105*(19*x+y+5) := by
  rw [size];have := linear x y;omega

theorem correct : wins (initial x y b) ↔ detector.eventually (code.row (input x y b)) := by
  rw [prepared]
  exact simulation.correct (begins x y b)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates
