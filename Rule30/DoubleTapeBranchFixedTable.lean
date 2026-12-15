import Rule30.DoubleTapeBranchGrowth

/-! Consecutive writes into one fixed lower cell, with B=1 or B=3.
The upper states recur every sixteen operations up to complementing
the two control cells. The target is initialized to zero for the
packed calculation and generalized by left permutivity. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction

def oddWord (v d : Bool) :=
  16*branchWord true true true true v+8+6*d.toNat

def deepTrail (v : Nat) : Nat → Nat
  | 0 => v
  | i+1 => deepTrail (evolve (v ||| (stockWord <<< 21)) 101 &&& 2097151) i

def checkTrail (x z : Nat) : List Nat → Bool
  | [] => deepTrail x 160 == z
  | y::ys => (deepTrail x 160 == y) && checkTrail y z ys

/-- Intermediate packed words used only to split the kernel computation. -/
def intermediateWords : Bool → Bool → List Nat
  | false, false => [217282,217705,217517,217895,217263,217659,217592,217953,
                     217290,217696,217510,217899,217252,217652,217587]
  | false, true  => [217286,217708,217512,217889,217257,217663,217596,217957,
                     217292,217703,217504,217902,217248,217651,217588]
  | true, false  => [217306,217721,217531,217912,217279,217641,217573,217969,
                     217299,217715,217520,217911,217268,217636,217582]
  | true, true   => [217308,217724,217532,217918,217274,217645,217570,217972,
                     217303,217716,217525,217906,217266,217635,217578]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 240000000 in
theorem fixedTable (v d : Bool) :
    checkTrail (oddWord v d) (oddWord v (!d)+d.toNat) (intermediateWords v d)=true ∧
    (evolve (deepTrail (oddWord v d) 160 ||| (stockWord <<< 21)) 24).testBit 0=
      (!(v && d)) := by
  cases v <;> cases d <;> decide +kernel

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Direction
