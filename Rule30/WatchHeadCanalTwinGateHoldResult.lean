import Rule30.WatchHeadCanalTwinGateHoldSource

/-! The same fixed schedule can hold a request until an arbitrary
lap, or forever. The source computation and the request preceding
the first effective control are ordinary Rule 30. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Hold
open Meter.Thirteen
open Two (Data)
open Line (ports)
set_option Elab.async false

def untilLap (m : Nat) : Schedule := fun k => decide (k<m)
def forever : Schedule := fun _ => true
def read (p : Data) (n k : Nat) := (ports p).2 && decide (firstLap p n≤k)

variable {e : Row} {p : Data} {n k : Nat}

theorem untouched (e : Row) (n : Nat) (a : (ports p).2=true) (l : k<firstLap p n) :
    run (Rail.row p e n) (13*k) 6=false := by
  have b := time p n
  by_cases g : 13*k<request p n
  · exact (ahead (intact e n a _ g)).1.1 (by omega)
  obtain ⟨d,m⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt g)
  have r := Rail.reaches e n (incomingIndex n) a
  rw [position] at r
  rw [m,run_add]
  exact (arrival r (t:=d) (by omega)).1.1 (by omega)

theorem memory (e : Row) (p : Data) (n k : Nat) (f : Schedule)
    (h : ∀j<k,f j=true) :
    active (Rail.row p e n) f k 6=read p n k := by
  cases a : (ports p).2
  · rw [active,(idle e n f a).1,read,a,Bool.false_and]
    have g := Rail.resting e n (incomingIndex n) a (13*k)
    rw [position] at g
    exact (ahead (g.phase (u:=10+13*k) (by unfold incomingIndex;omega))).1.1 (by omega)
  obtain ⟨r,q⟩ := arrivalAt e n f a
  rw [read,a,Bool.true_and]
  by_cases g : firstLap p n≤k
  · rw [decide_eq_true g]
    exact (q.repeat g (fun j _ b => h j b)).1.high
  rw [active,r _ (by omega),decide_eq_false g]
  exact untouched e n a (by omega)

theorem hold (e : Row) (p : Data) (n : Nat) :
    Silent (path (Rail.row p e n) forever) ∧
    ∀k,active (Rail.row p e n) forever k 6=read p n k := by
  refine ⟨?_,fun k => memory e p n k _ (fun _ _ => rfl)⟩
  cases a : (ports p).2
  · exact (idle e n forever a).2
  have s := (arrivalAt e n forever a).2
  apply silent
  intro i
  exact (s.repeat (j:=firstLap p n+i+1) (by omega) (fun _ _ _ => rfl)).2 i (by omega)

theorem release (e : Row) (n m : Nat) (a : (ports p).2=true) :
    let x := Rail.row p e n
    let k := max m (firstLap p n)
    (∀j,firstLap p n≤j → j≤k → Loaded (active x (untilLap m) j)) ∧
    Reports (path x (untilLap m)) k := by
  have s := (arrivalAt e n (untilLap m) a).2
  have v (j : Nat) (b : firstLap p n≤j) (u : j≤max m (firstLap p n)) :
      Pending (path (Rail.row p e n) (untilLap m)) j :=
    s.repeat b (fun i l g => decide_eq_true (by omega))
  exact ⟨fun j b u => (v j b u).1,
    (v _ (by omega) (by omega)).report (fun i l => decide_eq_false (by omega))⟩

theorem result (e : Row) (p : Data) (n m : Nat) :
    let x := Rail.row p e n
    let y := path x (untilLap m)
    (∀k≤m,y (13*k) 6=read p n k) ∧
    ((∃t,Cycle.alarm y t) ↔ Split.halt (ports p)) ∧
    ((ports p).2=true → Reports y (max m (firstLap p n))) ∧
    ((ports p).2=false → y=run x ∧ Silent y) := by
  refine ⟨fun k h => memory e p n k _ (fun i l => decide_eq_true (by omega)),?_,
    fun a => (release e n m a).2,idle e n _⟩
  rw [Split.outcome]
  cases a : (ports p).2
  · exact iff_of_false (fun ⟨t,h⟩ => ((idle e n (untilLap m) a).2 t).2 h) Bool.false_ne_true
  exact iff_of_true ⟨_,(release e n m a).2.2.2.2.2.1⟩ rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.TwinGate.Hold
