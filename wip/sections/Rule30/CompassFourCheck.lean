import Rule30.CompassPlane
import Rule30.CompassFourTable

/-!
One complete 512-tick run for each of the sixteen input states.
All 32,768 programs run in parallel. Each equality includes the
two spacers, all 48 program cells, and the whole blank right tail.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Four
open Plan.Packed (ones)

def lanes := 32768

def field (d b a c : Nat) :=
  joinBit lanes c (joinBit lanes a (joinBit lanes (ones lanes)
    (joinBit lanes 0 (joinBit lanes b (joinBit lanes d dictionary)))))

def repeatBit (v : Bool) := if v then ones lanes else 0

def first (d b a c : Bool) :=
  field (repeatBit d) (repeatBit b) (repeatBit a) (repeatBit c)

def slot (d : Bool) := if d then 7 else 0

def last (d b a c : Bool) :=
  field (repeatBit d ^^^ stripe 14 15)
    (repeatBit b ^^^ stripe (slot d) 15)
    (repeatBit a ^^^ stripe (slot d+1+b.toNat) 15)
    (repeatBit c ^^^ stripe (slot d+3+b.toNat+2*a.toNat) 15)

set_option maxHeartbeats 20000000
set_option maxRecDepth 20000

set_option Elab.async false

private theorem check0 :
    sweep lanes (first false false false false) 512=last false false false false := by
  decide +kernel

private theorem check1 :
    sweep lanes (first false false false true) 512=last false false false true := by
  decide +kernel

private theorem check2 :
    sweep lanes (first false false true false) 512=last false false true false := by
  decide +kernel

private theorem check3 :
    sweep lanes (first false false true true) 512=last false false true true := by
  decide +kernel

private theorem check4 :
    sweep lanes (first false true false false) 512=last false true false false := by
  decide +kernel

private theorem check5 :
    sweep lanes (first false true false true) 512=last false true false true := by
  decide +kernel

private theorem check6 :
    sweep lanes (first false true true false) 512=last false true true false := by
  decide +kernel

private theorem check7 :
    sweep lanes (first false true true true) 512=last false true true true := by
  decide +kernel

private theorem check8 :
    sweep lanes (first true false false false) 512=last true false false false := by
  decide +kernel

private theorem check9 :
    sweep lanes (first true false false true) 512=last true false false true := by
  decide +kernel

private theorem check10 :
    sweep lanes (first true false true false) 512=last true false true false := by
  decide +kernel

private theorem check11 :
    sweep lanes (first true false true true) 512=last true false true true := by
  decide +kernel

private theorem check12 :
    sweep lanes (first true true false false) 512=last true true false false := by
  decide +kernel

private theorem check13 :
    sweep lanes (first true true false true) 512=last true true false true := by
  decide +kernel

private theorem check14 :
    sweep lanes (first true true true false) 512=last true true true false := by
  decide +kernel

private theorem check15 :
    sweep lanes (first true true true true) 512=last true true true true := by
  decide +kernel

theorem verified (d b a c : Bool) : sweep lanes (first d b a c) 512=last d b a c := by
  cases d <;> cases b <;> cases a <;> cases c
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15

end Rule30.Rotor.Front.Pair.Compass.Four
