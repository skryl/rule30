import Rule30.DoubleRelayWatchBeatLate
import Rule30.DoubleRelayWireEdit

/-! The first missing high can be detected on any remaining program,
even after toggling the most recent physical sign. -/
namespace Rule30.Two.Feedback.Five.Watch.Wire
set_option Elab.async false
open Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Column

variable {m : Nat} {ds : Tape} {q : Bool} {x : Row} {d : OutPort.Digit}

theorem At.beat (h : At m x ds q) :
    Window.Rhythm x (flow ds q) (horizon m-13*ds.length)
      (13*ds.length+Window.lag (horizon m)+1) := by
  obtain ⟨k,b⟩ := h.openKey
  rw [←b]
  exact Window.beatLate h.east.blank (Nat.mul_le_mul_left 13 h.le) k

theorem At.forcedBeat (h : At m x (d::ds) q) :
    Window.Rhythm (changed m (d::ds) x) (flow ds (!OutPort.sign d q))
      (horizon m-(2+13*ds.length)) (2+13*ds.length+Window.lag (horizon m)+1) := by
  obtain ⟨k,b⟩ := h.force.openKey
  rw [←run_add] at k b
  rw [←b]
  apply Window.beatLate h.edit.blank _ k
  have u := h.le;rw [List.length_cons] at u
  unfold horizon;omega

theorem At.missing (h : At m x ds q) (t : Nat) :
    Heartbeat.breaks x t ↔ flow ds q=true ∧ t=13*ds.length+Window.lag (horizon m)+1 :=
  h.beat.first t

theorem At.forcedMissing (h : At m x (d::ds) q) (t : Nat) :
    Heartbeat.breaks (changed m (d::ds) x) t ↔
      flow ds (!OutPort.sign d q)=true ∧ t=2+13*ds.length+Window.lag (horizon m)+1 :=
  h.forcedBeat.first t

end Rule30.Two.Feedback.Five.Watch.Wire
