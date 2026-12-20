import Rule30.GridRevisitClockRailEightCounter
import Rule30.GridRevisitClockRailCounterRestartAlarm

/-!
A single vertical detector for the branch-and-restart counter.
No expansion of the instruction stream is needed. An arbitrary
number of live, destructive tests can precede the last zero test.
-/
namespace Rule30.Grid.Revisit.ClockRail.Eight
open Cap (Layout Line close)
open Machine (Safe value Cmd)
set_option Elab.async false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12500

variable {k i s n d p r t j l c z : Nat} {y : Row} {b : Bool} {u : List Cmd}
open Machine.Restart

variable {v : List Op} {a : Bool}

theorem restartHit (h : Valid v (0,a)) (f : result v a=0) :
    hit (input v a 44) (-6) (begin v 44-1913) := by
  have g := delivers (offset v 44) h
  rw [show speedBit v a=false by simp [speedBit,Machine.Restart.bit,f]] at g
  simpa only [Nat.mul_zero,Nat.sub_zero] using
    pass (j:=0) (layout v 44) g (by rfl)

theorem restart (h : Valid v (0,a)) :
    rings (input v a 44) (-6) ↔ result v a=0 := by
  constructor
  · intro t
    by_cases q : result v a=0
    · exact q
    exact False.elim (inhibited (layout v 44) (delivers _ h)
      (Or.inr (by simp [speedBit,Machine.Restart.bit,q])) t)
  exact fun f => ⟨_,restartHit h f⟩

end Rule30.Grid.Revisit.ClockRail.Eight
