import Rule30.ForwardLoomOffsetResult

/-! Positive-duration simulation, with the raw parser on the
very same ordinary orbit as the fixed detector. -/
namespace Rule30.SparseTag.Offset
open Rotor.Front.Pair.Compass.Queue.Flare
open ForwardLoom.Scale (detector)

variable (d m n : Nat) (b : Bool)

theorem trace : Record.Trace (raw d m n b) (clock d m n b) := by
  have h := detects d m n b
  rw [encoded] at h
  refine ⟨loaded ..,rfl,rfl,Select.steady d (fields m n) b,?_,h⟩
  intro t l
  rw [length] at l
  exact (actual d m n b).2.2.2 _ (by omega)

theorem initialized :
    Record.simulation.Rel (CTS.initial program (raw d m n b)) (code.row (raw d m n b)) := by
  rw [encoded,←(actual d m n b).1]
  exact (trace d m n b).initial

theorem onTime (h : chosen m n) :
    Record.stamp (raw d m n true) (Select.index d (fields m n))=(station d m n).ticks := by
  change Record.stamp (Select.raw d (fields m n) true) _=(Select.station d (central (m+n))).ticks
  rw [center m n h]
  exact Select.onTime ..

end Rule30.SparseTag.Offset
