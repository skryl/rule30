import Rule30.ForwardLoomBobbinNonregular
import Rule30.ForwardLoomBobbinLogicResult
import Rule30.CompassQueueDiagonalSerial

namespace Rule30.ForwardLoom.Bobbin.Machine

open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Fifo (load compiled)
open Fifo.Depth (stops)

/-- Feed a finite word substitution to an existing installer. No change
to the left or right period, no extra evolution and no time bound. -/
def precode (e : Encoding) (f : Word → Word) : Encoding where
  left := e.left
  right := e.right
  start w := e.start (f w)
  data w := e.data (f w)

theorem installed (e : Encoding) (f : Word → Word) (w : Word) :
    (precode e f).row w=e.row (f w) := rfl

/-- The physical input contains only X and Y records, then one zero. -/
def records := precode (Queue.code source) load
def raw := precode records Fifo.code

theorem blank : raw.left.bits=[false] ∧ raw.right.bits=[false] := by
  exact ⟨rfl,rfl⟩

/-- A run of the restarted Queue reader. Its comparisons are not bounded. -/
def report (x : Row) := ∃ m t, Queue.Report source.size (Queue.data source).length x m t

theorem exactReader (w : Word) :
    report ((Queue.code source).row w) ↔ stops w :=
  (Queue.observer source w).symm

theorem exactRecords (u : Word) : report (records.row u) ↔ stops (load u) :=
  exactReader _

theorem exactTape (w : Word) : report (raw.row w) ↔ stops w := by
  rw [raw,installed,exactRecords]
  exact Fifo.equivalent w

/-- A physical report cannot precede exhaustion in the original table.
The two time units here are source commands m and physical ticks t. -/
theorem reportTime (w : Word) {m t : Nat}
    (h : Queue.Report source.size (Queue.data source).length (raw.row w) m t) :
    Fifo.lag w≤m ∧ line source w (m-Fifo.lag w)=[] ∧ m<t := by
  rw [raw,installed,records,installed] at h
  change Queue.Report _ _ ((Queue.code source).row (compiled w)) m t at h
  have u := Queue.sound (Queue.ready source (compiled w)) h
  exact ⟨((Fifo.shifted w m).mp u.1).1, ((Fifo.shifted w m).mp u.1).2, u.2⟩

/-- Every nonempty source state after the expanded first sweep has
an actual moving visit, with no imposed execution horizon. -/
theorem visit (w : Word) {k : Nat} (l : w.length≤k) (h : line source w k≠[]) :
    ∃ s≥Fifo.lag w+k, Logic.Visit (compiled w) (Fifo.lag w+k) s := by
  apply Logic.real
  rwa [Fifo.continued _ _ l]

theorem equality (i j : Nat) :
    report (records.row (Fifo.Depth.bitPrefix i ++ Fifo.Depth.bitSuffix j)) ↔ i=j :=
  (exactRecords _).trans (Fifo.Depth.eqBits i j)

/-- Finite-state recognition of the *input* to this observer is impossible.
This says nothing by itself about how hard the physical dynamics are. -/
theorem nonregular (n : Nat) (step : Fin n → Bool → Fin n)
    (z : Fin n) (accept : Fin n → Prop) :
    ¬∀u,accept (u.foldl step z) ↔ report (records.row u) :=
  fun h => Fifo.Depth.nonregular n step z accept (fun u => (h u).trans (exactRecords u))

end Rule30.ForwardLoom.Bobbin.Machine
