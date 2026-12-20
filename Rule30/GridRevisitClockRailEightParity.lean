import Rule30.GridRevisitClockRailEightCounter
import Rule30.GridRevisitClockRailParityCheck

/-!
The same eight-tick word at site −6 tests an unbounded count with
a live parity digit. The entire script occupies one board. The
terminal instruction brings even and odd nonzero counts to the
same decision without an observer measuring the train.
-/
namespace Rule30.Grid.Revisit.ClockRail.Eight
open Parity Parity.Check
set_option Elab.async false
set_option maxHeartbeats 5000000

variable {v : List Op} {a : Bool}

theorem parityHit (h : Safe a.toNat v) (f : Check.result v a=0) :
    hit (input v a 44) (-6) (Check.begin v 44-1913) := by
  have g := Check.delivers (offset v 44) h
  rw [show speedBit v a=false by simp [speedBit,Machine.Restart.bit,f]] at g
  simpa only [Nat.mul_zero,Nat.sub_zero] using
    pass (j:=0) (Check.layout v 44) g (by rfl)

theorem parity (h : Safe a.toNat v) :
    rings (input v a 44) (-6) ↔ Check.result v a=0 := by
  constructor
  · intro t
    by_cases q : Check.result v a=0
    · exact q
    exact False.elim (inhibited (Check.layout v 44) (Check.delivers _ h)
      (Or.inr (by simp [speedBit,Machine.Restart.bit,q])) t)
  exact fun f => ⟨_,parityHit h f⟩

end Rule30.Grid.Revisit.ClockRail.Eight
