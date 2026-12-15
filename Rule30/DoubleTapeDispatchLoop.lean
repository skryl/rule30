import Rule30.DoubleTapeDispatchSignal
import Rule30.TwoColumnBlindFive

/-! A table's first stationary reply starts a physical count.
The same result remains readable from genuine recurring overflows
and can be reversed by changing any one circulating carry. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Counter
open Loop
open Two
open Two.Ray (Table)
open Two.Column.Path (complete covers capacity fits)
set_option Elab.async false

variable {m : Nat}

def connected (p : Table m) (s : Two.Ray.State m) (h : Nat) :=
  (program p s h).graft 4 alternating

theorem horizon (p : Table m) (s : Two.Ray.State m) (h : Nat) :
    Counting (connected p s h) (∃ i, i≤h ∧ stopped p (iterateSource (Two.step p) s i)) :=
  (program p s h).count 4 (bounded p s h).1

theorem completeCount (p : Table m) (s : Two.Ray.State m) {b h : Nat}
    (e : complete s.pc b h) (l : covers s b) :
    Counting (connected p s h) (Halts (Two.step p) (stopped p) s) :=
  (program p s h).count 4 (cutoff p s e l).1

theorem small (p : Table m) (s : Two.Ray.State m) (v : m+1≤5) :
    Counting (connected p s (Column.Path.Blind.deadline m (capacity s)))
      (Halts (Two.step p) (stopped p) s) :=
  completeCount p s (Column.Path.Blind.cutoff _ _ v) (fits s)

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Counter
