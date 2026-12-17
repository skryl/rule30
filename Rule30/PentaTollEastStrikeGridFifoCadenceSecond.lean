import Rule30.PentaTollEastStrikeGridFifoCadenceSync

/-! The two additional external checks for the second actionable
slot. No inference is made about any later pickup. -/
namespace Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Startup
open DoubleRelay.Bobbin
set_option Elab.async false
set_option maxHeartbeats 1300000
set_option maxRecDepth 1500

def second : Prop := pickup (control 2) 19=false ∧ pickup (control 6) 19=false

theorem both {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))
    (h : sample) (g : second) (t : Nat) (l : t<18419617) :
    ¬Plate.alarm.fires (run (Probe.fixedBoard p s).x t) := by
  have z : initial gate (Probe.fixedBoard p s).x := by
    dsimp only [Probe.fixedBoard,board,image]
    exact seed fixed _
  intro v
  obtain ⟨j,b,i,r,u⟩ := (Cadence.exact z t).mp v
  rw [hit,gate] at u
  split at u
  · rcases (show 2*i+1=5 ∨ 2*i+1=19 by omega) with e|e
    · rw [e,common p s 5 (by decide)] at u
      rcases either p s with q|q
      · rw [q,h.1] at u;contradiction
      rw [q,h.2] at u;contradiction
    rw [e,common p s 19 (by decide)] at u
    rcases either p s with q|q
    · rw [q,g.1] at u;contradiction
    rw [q,g.2] at u;contradiction
  exact (by decide : ∀b,Admission.apply Admission.off b≠true) _ u

end Rule30.Penta.Toll.East.StrikeGrid.Fifo.Cadence.Startup
