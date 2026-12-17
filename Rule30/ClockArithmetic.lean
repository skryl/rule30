import Rule30.ClockPassage
import Rule30.GridDelayIncrement

/-!
How far can the arithmetic receivers be extended while keeping
the entire waiting strip on a single short clock?
-/
namespace Rule30.ClockPassage
open Grid.DelayWord

set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

theorem base : Matches 68 near far := by unfold Matches; decide +kernel

def dbl (d x : Nat) := x % (2^d) ||| (x <<< d)

theorem Matches.double {d a b : Nat} (h : Matches d a b) (d34 : d % 34 = 0) :
    Matches (d+d) (dbl d a) (dbl d b) := by
  intro i
  have hlt := i.isLt
  by_cases lt : i.val < d
  · have f := h ⟨i.val,lt⟩
    simpa [dbl, Nat.testBit_or, Nat.testBit_shiftLeft, lt, show ¬ i.val ≥ d by omega] using f
  have f := h ⟨i.val-d,by omega⟩
  dsimp only [ForwardLoom.Weave.pair] at f ⊢
  rw [show (17+(i.val-d))%34 = (17+i.val)%34 by omega] at f
  simpa [dbl, Nat.testBit_or, Nat.testBit_shiftLeft, lt, show i.val ≥ d by omega] using f

theorem half_extra (u : Bool) :
    Limit 68 6 (Adder.literal u) (if u then 4 else 66) := by
  apply tight (by decide) base
  cases u <;> decide +kernel

def fullExtra (u v : Bool) := if u then (if v then 7 else 21) else (if v then 0 else 63)

theorem full_extra (u v : Bool) :
    Limit 68 9 (FullAdder.literal u v) (fullExtra u v) := by
  apply tight (by decide) base
  cases u <;> cases v <;> decide +kernel

theorem short_increment (a : Increment.Digit) : Limit 136 5 (Increment.raw a) 1 := by
  apply tight (by decide) (base.double (by decide))
  revert a
  decide +kernel

theorem medium_increment (a : Increment.Digit) : Limit 272 5 (Increment.raw a) 2 := by
  apply tight (by decide) ((base.double (by decide)).double (by decide))
  revert a
  decide +kernel

theorem long_increment (a : Increment.Digit) : Limit 544 5 (Increment.raw a) 4 := by
  apply tight (by decide) (((base.double (by decide)).double (by decide)).double (by decide))
  revert a
  decide +kernel

theorem longer_increment (a : Increment.Digit) : Limit 1088 5 (Increment.raw a) 21 := by
  apply tight (by decide)
    ((((base.double (by decide)).double (by decide)).double (by decide)).double (by decide))
  revert a
  decide +kernel

end Rule30.ClockPassage
