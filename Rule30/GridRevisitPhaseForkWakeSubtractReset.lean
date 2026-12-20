import Rule30.GridRevisitPhaseForkWakeSubtractMask

/-!
The same 17 input pairs re-arm the nine-pair arithmetic interface
for any eastern continuation. The single incoming control c becomes
the first and third borrow. All subsequent operands remain available.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Reset
open LampStop.Borrow
open LampStop.Borrow.Triple
open Diagonal (Digit)
set_option maxHeartbeats 3000000
set_option maxRecDepth 4500

def two := [0,3,0,3,3,3,0,3,0,3,3,3,0,3,3,0,3].map digit
theorem length : two.length=17 := rfl

theorem verified (c : Bool) : Mask.check c two (key c false c)=true := by
  cases c <;> decide +kernel

variable {x : Row} {j : Int} {c : Bool} {v tail : List Digit} {w : List Bool}

theorem feed (h : Port x j c (two ++ v)) :
    Reads x (j-1) 17 v ∧ trim (line x j 17 9)=key c false c :=
  Mask.pass h (verified c)

theorem ready (h : Port x j c (two ++ (Triple.program w ++ tail))) :
    Ready x j 17 c false c w := by
  obtain ⟨r,s⟩ := feed h
  refine ⟨?_,fun _=>rfl,s⟩
  intro i l
  rw [r _ (by rw [List.length_append];omega),List.getElem_append_left l]

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Reset
