import Rule30.LampHopFront
import Rule30.LampHopData

/-!
Three consecutive trips of the same empty-input clock. A write that
returns from one trip launches the next, from the very same cell on
the same row. The two assignments used in each causal test are local
to that trip. The original computation has no assignments at all.
-/
namespace Rule30.Quick.LampHop
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- The overlap identifies full unedited rows, including the
unbounded memory outside the detector. -/
def Joins (s t : Trip) := s.finish=t.start ∧ s.last=t.first ∧
  s.path (row 3) s.first true=run (row 3) t.start

theorem alpha : first.Fresh := Trip.fresh one (by decide)
theorem beta : second.Fresh := Trip.fresh two (by decide)
theorem gamma : third.Fresh := Trip.fresh three (by decide)

theorem chain : first.Fresh ∧ second.Fresh ∧ third.Fresh ∧
    Joins first second ∧ Joins second third :=
  ⟨alpha,beta,gamma,⟨rfl,rfl,alpha.unchanged⟩,⟨rfl,rfl,beta.unchanged⟩⟩

/-- Exact readings of the stationary command, distant write and
return on the empty-payload clock. -/
theorem timeline :
    let u := code.row []
    run u 9 5=true ∧ run u 57 53=true ∧
    run u 277 5=true ∧ run u 666 394=true ∧
    run u 2289 5=true ∧ run u 4577 2293=true ∧ run u 14769 5=false := by
  dsimp only
  rw [encoded]
  exact ⟨alpha.first.value,alpha.written,beta.first.value,beta.written,
    gamma.first.value,gamma.written,gamma.last.value⟩

/-- On the final trip, the distant one prevents the alarm.
Restoring the previous zero makes the receiver delay its next
instruction. Both conclusions hold for either starting value. -/
theorem last (a b : Bool) :
    let v := third.path (row 3) a b
    v 5=(!b) ∧ LampMiss.enabled v ∧
    (alarm.fires (run v 14) ↔ b=false) ∧
    (Pace.clocked.fires (run v 16) ↔ b=true) ∧
    (b=false → Pace.clocked.fires (run v 24)) := by
  have w := gamma.comparison a b
  obtain ⟨_,_,_,g,k,r⟩ := gamma.toFeedback.answer a b
  rw [←run_add] at g k r
  have p := w.value
  rw [show (b==third.last)=(!b) by cases b <;> decide] at p
  exact ⟨p,⟨_,w.slot⟩,g,k.trans (by cases b <;> decide),r⟩

end Rule30.Quick.LampHop
