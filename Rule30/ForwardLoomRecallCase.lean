import Rule30.ForwardLoomRecallHeart

/-! Concrete same-run return from storage after all sites through
84 have aligned. The read pulse comes from the actual execution. -/
namespace Rule30.ForwardLoom.Recall
open Seam

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem example85 : Open 5 25 208 128 84 := by
  refine ⟨?_,?_,?_,?_,?_,?_,142,by decide,?_⟩ <;> decide +kernel

def exampleRow (b : Bool) := board 5 25 208 128 b

theorem exampleClock :
    (∀s,Seam.beat (exampleRow true) s=true) ∧
      Missing (exampleRow false) 862 :=
  heartbeat (i:=734) example85 rfl

theorem exampleHalt (b : Bool) :
    Halts CTS.next CTS.halted (target 5 25 b) ↔ doubleLow (exampleRow b) :=
  exact (show test 5 25 208 128=true from example85.valid) b

theorem exampleStorage :
    let X := run (exampleRow true) 1468
    let Y := run (exampleRow false) 1468
    LeftOf X Y 84 ∧ X 85≠Y 85 ∧
      firstGap (reverseAt X 84) 256 ∧ ¬doubleLow (reverseAt Y 84) :=
  stored example85

theorem exampleCause :
    firstGap (exampleRow false) 1724 ∧ ¬doubleLow (exampleRow true) ∧
    (∀s<1468,¬gapAt (exampleRow true) s ∧ ¬gapAt (exampleRow false) s) ∧
    firstGap (reverseAt (run (exampleRow true) 1468) 84) 256 ∧
    ¬doubleLow (reverseAt (run (exampleRow false) 1468) 84) :=
  causal example85

end Rule30.ForwardLoom.Recall
