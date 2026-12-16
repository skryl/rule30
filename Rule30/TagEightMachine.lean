import Rule30.TagEightParity
import Rule30.ForwardLoomBobbinRelay

namespace Rule30.TagEight

open Rotor.Front.Pair.Compass
open ForwardLoom.Bobbin.Machine (Wire)
open ForwardLoom.Bobbin.Fifo.Depth (separate infinite)

/-- The basic eight-phase interpreter on a single Rule 30 orbit.
The predicate on the right uses the moving Queue reader. -/
def report (x : Row) := ∃ m t, Queue.Report 8 (Queue.data (program rules)).length x m t

def install := Queue.code (program rules)

theorem decoded (v : Tape) :
    report (install.row (encode v)) ↔ stops rules v :=
  (Queue.observer (program rules) (encode v)).symm.trans (halts rules v)

theorem test (i j : Nat) :
    report (install.row (left i++right j)) ↔ i=j :=
  (Queue.observer (program rules) _).symm.trans (compare i j)

theorem nonregular (n : Nat) (f : Fin n → Bool → Fin n) (q : Fin n)
    (accept : Fin n → Prop) :
    ¬∀w,accept (w.foldl f q) ↔ report (install.row w) := by
  intro h
  exact infinite n _ (separate f q accept left right
    (fun i j => (h _).trans (test i j)))

/-- A uniform sender for a different table can use the same receiver.
The sender hypotheses remain to be discharged. -/
theorem receiver (p : Rules) (e : Encoding) (n : Nat) (v : Tape)
    (wire : Wire (program p) e n (encode v)) :
    (stops p v ↔ Queue.Flare.Column.detects (e.row (encode v))) ∧
    (stops p v ↔ Queue.Flare.Prefix.alarm.eventually (e.row (encode v))) := by
  rw [←halts]
  exact ⟨wire.correct,wire.spatial⟩

end Rule30.TagEight
