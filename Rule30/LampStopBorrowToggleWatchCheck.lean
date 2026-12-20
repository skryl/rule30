import Rule30.LampStopBorrowToggleWatch
import Rule30.LampStopBorrowToggleCode

/-! Exhaust all 20 legal adjacent records and every tick between them.
The detector word occurs exactly on a carry. -/
namespace Rule30.LampStop.Borrow.Toggle.Watch
set_option Elab.async false
set_option maxHeartbeats 100000000
set_option maxRecDepth 24000

theorem seam : ∀u s op, ∀t : Fin 24,
    shows (pulse u s 3) (pulse op (s ^^ u) 0) t.val=false := by decide +kernel

theorem inside : ∀op s, ∀i : Fin 3, ∀t : Fin 24,
    shows (pulse op s i.castSucc) (pulse op s i.succ) t.val=
      (s && op && decide (i.val=0) && decide (t.val=0)) := by decide +kernel

end Rule30.LampStop.Borrow.Toggle.Watch
