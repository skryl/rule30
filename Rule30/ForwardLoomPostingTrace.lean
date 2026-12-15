import Rule30.ForwardLoomPostingResult

/-! Positive-duration simulation, with the raw parser on the
very same ordinary orbit as the fixed detector. -/
namespace Rule30.SparseTag.Posting
open Offset (width pair fields raw length central representative chosen center source)
open Rotor.Front.Pair.Compass.Queue.Flare
open ForwardLoom.Scale (detector)

variable (d m n : Nat) (b : Bool)

theorem trace : Record.Trace (raw (d+1) m n b) (clock d m n b) := by
  have h := detects d m n b
  rw [encoded] at h
  refine ⟨loaded ..,rfl,rfl,Select.steady (d+1) (Offset.fields m n) b,?_,h⟩
  intro t l
  rw [length] at l
  exact (actual d m n b).2.2.2 _ (by omega)

theorem initialized :
    Record.simulation.Rel (CTS.initial program (raw (d+1) m n b)) (code.row (raw (d+1) m n b)) := by
  rw [encoded,←(actual d m n b).1]
  exact (trace d m n b).initial

theorem onTime (h : chosen m n) :
    Record.stamp (raw (d+1) m n true) (ready d (Offset.fields m n))=(station d m n).ticks := by
  rw [(trace d m n true).time]
  change _=(clock d m n true).P*age d (central (m+n))
  rw [center m n h,ageEq]
  rfl

end Rule30.SparseTag.Posting
