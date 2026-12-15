import Rule30.DoubleTapeSensorSource

/-! The positive word detects the original source. The second
word reports either a negative answer or the first live veto.
All initial sites beyond T+1 are free in either statement. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
open Two.Feedback
set_option Elab.async false

namespace Code
variable (c : Code) (s : Five.State)

def sensor := Sensor.mount (shift (c.row s) 1) (8*c.delay)

theorem monitor {P : Prop} (h : Beacon.Signal (c.beacon s) (8*c.delay) P) :
    Sensor.Report (c.sensor s) (8*c.delay) P := by
  have e := h.2.2.2.2
  rw [beacon,(c.incoming s).arrive.2] at e
  exact Sensor.report (c.incoming s) e

theorem sensorEnd (i : Int) (lo : max 0 c.lastSite≤i) : c.sensor s i=false := by
  have e : c.sensor s i=shift (c.row s) 1 i := Five.FromRay.high _ _ _ _ _ (by omega)
  exact e.trans ((c.patch s).2 _ (by omega))

end Code

namespace Sensor
open Two
open Two.Ray (Table)
open Two.Column.Path (complete covers capacity fits)
variable {m : Nat}

def row (p : Table m) (s : Two.Ray.State m) (h : Nat) := (Counter.program p s h).sensor 4

theorem timed (p : Table m) (s : Two.Ray.State m) (h : Nat) :
    Report (row p s h) (Beacon.arrival p s h)
      (∃ i, i≤h ∧ stopped p (iterateSource (Two.step p) s i)) :=
  (Counter.program p s h).monitor 4 (Beacon.timed p s h)

theorem terminal (p : Table m) (s : Two.Ray.State m) {h : Nat}
    (bound : ∀ i, Reach.First.atStep p s i → i≤h) :
    Report (row p s h) (Beacon.arrival p s h) (Halts (Two.step p) (stopped p) s) :=
  (Counter.program p s h).monitor 4 (Beacon.terminal p s bound)

theorem resolved (p : Table m) (s : Two.Ray.State m) {b h : Nat}
    (e : complete s.pc b h) (l : covers s b) :
    Report (row p s h) (Beacon.arrival p s h) (Halts (Two.step p) (stopped p) s) :=
  (Counter.program p s h).monitor 4 (Beacon.resolved p s e l)

theorem six (p : Table m) (s : Two.Ray.State m) (v : m+1≤6) :
    let h := Column.Path.Transfer.cutoff m (capacity s)
    Report (row p s h) (Beacon.arrival p s h) (Halts (Two.step p) (stopped p) s) :=
  (Counter.program p s _).monitor 4 (Beacon.six p s v)

theorem paired (p : Table m) (s : Two.Ray.State m) (v : Column.Path.Transfer.pair p) :
    let h := Column.Path.Height.deadline m (capacity s*2+25)
    Report (row p s h) (Beacon.arrival p s h) (Halts (Two.step p) (stopped p) s) :=
  (Counter.program p s _).monitor 4 (Beacon.paired p s v)

theorem external_six (p : Table m) (s : Two.Ray.State m) (v : m+1≤6) (y : Row) :
    let h := Column.Path.Transfer.cutoff m (capacity s)
    let t := Beacon.arrival p s h
    (∀ i : Int, i≤t+1 → y i=row p s h i) →
      ((alarm true).eventually y ↔ Halts (Two.step p) (stopped p) s) ∧
      ((alarm false).eventually y ↔ ¬Halts (Two.step p) (stopped p) s ∨
        ∃ i, accept (observed y t i)=false) := by
  intro h t a
  have f := (six p s v).upper a
  exact ⟨f.accepts,f.halts⟩

end Sensor
end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch
