import Rule30.TwoSixValveLearnPort

/-!
A native launch inside the existing one-instruction DECY loader.
The first ten tap values fix 25 consecutive physical cells, even
though the accepted time and the rest of the log are unbounded.
-/
namespace Rule30.Two.Six.Valve.Native
open Packet (evolve)

abbrev Digit := Fin 5
def pre (q : Bool) := [true,false,true,false,false,true,true,q]
def key (d : Digit) := pre (d.val.testBit 0) ++ [d.val.testBit 1,d.val.testBit 2]
def start (q : Bool) := if q then 16777450 else 16777451
def word (d : Digit) := [31055571,31055712,31055577,31055720,31055574][d.val]!
def date (d : Digit) := [333,973,77,717,845][d.val]!
def index (i : Fin 10) := [23,21,20,18,17,15,9,8,3,2][i.val]!

theorem pre_length (q : Bool) : (pre q).length=8 := rfl

theorem key_length (d : Digit) : (key d).length=10 := rfl

theorem packed (q : Bool) : Loader.pack (pre q)=start q := by decide +revert +kernel

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

theorem rightmost (q : Bool) (i : Fin 10) :
    (evolve (start q) (2^i.val) ^^^ start q) >>> index i=1 := by decide +revert +kernel

theorem period (q : Bool) : evolve (start q) (2^10)=start q := by decide +revert +kernel

theorem used (d : Digit) :
    date d<2^10 ∧ evolve (start (d.val.testBit 0)) (date d)=word d := by
  decide +revert +kernel

theorem observed (d : Digit) (i : Fin 10) :
    (word d).testBit (index i)=(key d)[i.val]'(by rw [key_length];exact i.isLt) := by
  decide +revert +kernel

end Rule30.Two.Six.Valve.Native
