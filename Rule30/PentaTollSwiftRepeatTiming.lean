import Rule30.PentaTollSwiftRepeatInterval
import Rule30.PentaTollSwiftRepeatSensor

/-! Timing-only recognition on the single-assignment construction.
The local detector needs neither program labels nor command times.
The external wire in `screen` is still part of the simulated dynamics. -/
namespace Rule30.Penta.Toll.Swift.Port
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false

variable {p : Program} {d : Nat} {v : Nat → Bool} {f : Stream}

theorem oddSafe (p : Program) (d : Nat) (v : Nat → Bool) (f : Stream) (j : Nat) :
    labels p d v f (2*j+1)≠2 := by
  rw [labels,show (2*j+1)/2=j by omega,show (2*j+1)%2=1 by omega]
  change (p j).dest (state p d v f j)≠2
  rw [Rule.dest]
  split
  · exact (show ∀q,Eye.launchState q≠2 by decide) _
  exact (show ∀q,Eye.state q false≠2 by decide) _

theorem Runs.intervalAt (h : Runs p d v f) (t : Nat) :
    interval (film p d v f) t ↔ sparse (film p d v f) (t+period+70) :=
  h.trace.spacing (oddSafe p d v f) t

end Rule30.Penta.Toll.Swift.Port

namespace Rule30.Penta.Toll.Swift.Nine.Repeat
open Rule30.HiddenTile.Holly.Home (period)
set_option Elab.async false
variable (p : Two.CM.Table) (σ : Two.CM.State)

theorem timing (t : Nat) :
    Port.interval (screen (board p σ)) t ↔
    sparse (screen (board p σ)) (t+period+70) := by
  rw [visible]
  exact (running p σ).intervalAt _

theorem timingLate :
    (∀n,∃t,n≤t ∧ Port.interval (screen (board p σ)) t) ↔ Two.CM.Terminates p σ := by
  rw [←late p σ]
  constructor
  · intro h n
    obtain ⟨t,a,b⟩ := h n
    exact ⟨_,by exact Nat.le_trans a (Nat.le_trans (Nat.le_add_right t period)
      (Nat.le_add_right (t+period) 70)),(timing p σ t).mp b⟩
  intro h n
  obtain ⟨t,a,b⟩ := h (n+period+70)
  refine ⟨t-(period+70),by omega,(timing p σ _).mpr ?_⟩
  rwa [show t-(period+70)+period+70=t by omega]

theorem timingHalt :
    (∃t,Port.interval (screen (board p σ)) t) ↔ Two.CM.Terminates p σ := by
  constructor
  · rintro ⟨t,h⟩
    exact (sensor p σ).mp ⟨_,(timing p σ t).mp h⟩
  intro h
  obtain ⟨t,_,a⟩ := (timingLate p σ).mpr h 0
  exact ⟨t,a⟩

end Rule30.Penta.Toll.Swift.Nine.Repeat
