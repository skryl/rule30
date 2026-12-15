import Rule30.DoubleTapeBeaconSource

/-! One fixed all-tick detector and a reissued positive answer.
The horizon is explicit, or discharged by a proved bound on
the first halt of the two-counter source. -/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Beacon
open Two
open Two.Ray (Table)
open Two.Column.Path (complete covers capacity fits)
set_option Elab.async false

variable {m : Nat}

def row (p : Table m) (s : Two.Ray.State m) (h : Nat) := (Counter.program p s h).beacon 4
def arrival (p : Table m) (s : Two.Ray.State m) (h : Nat) := 8*(Counter.program p s h).delay

theorem timed (p : Table m) (s : Two.Ray.State m) (h : Nat) :
    Signal (row p s h) (arrival p s h)
      (∃ i, i≤h ∧ stopped p (iterateSource (Two.step p) s i)) :=
  (Counter.program p s h).signal 4 (Counter.bounded p s h).1

theorem terminal (p : Table m) (s : Two.Ray.State m) {h : Nat}
    (bound : ∀ i, Reach.First.atStep p s i → i≤h) :
    Signal (row p s h) (arrival p s h) (Halts (Two.step p) (stopped p) s) := by
  apply (Counter.program p s h).signal 4
  apply (Counter.bounded p s h).1.trans
  constructor
  · exact fun ⟨i,_,e⟩ => ⟨i,e⟩
  rintro ⟨i,e⟩
  obtain ⟨j,_,u⟩ := (Reach.First.early p s i).mpr ⟨i,Nat.le_refl _,e⟩
  exact ⟨j,bound _ u,u.1⟩

theorem resolved (p : Table m) (s : Two.Ray.State m) {b h : Nat}
    (e : complete s.pc b h) (l : covers s b) :
    Signal (row p s h) (arrival p s h) (Halts (Two.step p) (stopped p) s) :=
  (Counter.program p s h).signal 4 (Counter.cutoff p s e l).1

theorem six (p : Table m) (s : Two.Ray.State m) (v : m+1≤6) :
    let h := Column.Path.Transfer.cutoff m (capacity s)
    Signal (row p s h) (arrival p s h) (Halts (Two.step p) (stopped p) s) :=
  resolved p s (Column.Path.Transfer.complete_six _ _ v) (fits s)

theorem paired (p : Table m) (s : Two.Ray.State m) (v : Column.Path.Transfer.pair p) :
    let h := Column.Path.Height.deadline m (capacity s*2+25)
    Signal (row p s h) (arrival p s h) (Halts (Two.step p) (stopped p) s) :=
  terminal p s (fun _ u => Nat.le_of_lt (Column.Path.Transfer.limit u (fits s) v))

theorem fires_six (p : Table m) (s : Two.Ray.State m) (v : m+1≤6) :
    alarm.eventually (row p s (Column.Path.Transfer.cutoff m (capacity s))) ↔
      Halts (Two.step p) (stopped p) s :=
  (six p s v).eventually

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Receiver.Wave.Dispatch.Beacon
