import Rule30.ForwardLoomPocketCode

/-! Consecutive samples, the lag-eleven comparison and the three-cell
alarm all describe the same event with no deadline in the test. -/
namespace Rule30.ForwardLoom.Spark.Pocket
open Rotor.Front.Pair.Compass.Queue
open Rotor.Front.Pair.Compass.Queue.Flare
open Fast (Clock Top)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Watched.Control.Motion.Vault.Ray (walk)
open Two.Feedback.Five.Watch
open SparseTag.Tide hiding walk
open Column.Heartbeat (pulse lost breaks)
set_option maxRecDepth 4000

def board (a b : Bool) := code.row [a,b]
def stops (a b : Bool) := Halts CTS.next CTS.halted (CTS.initial program [a,b])
def date (a : Bool) := if a then 69592 else 4274
def pin (a : Bool) : Int := if a then 32906 else 2031
variable (a b : Bool)

theorem whereAt : Window.pin (duration a)=pin a := by cases a <;> decide +kernel
theorem whenAt : Near.due (duration a)=date a := by cases a <;> decide +kernel

theorem armed : Armed (board a b) (Flare.site 0) := by
  rw [board,layout]
  exact Window.armed (Near.gateShift (Near.activate _ (opening a b)))

theorem release : run (board a b) (duration a) (pin a)=(!b) := by
  rw [board,layout,←whereAt,Near.moves,Near.slide,Near.sensor,Cable.Oscillator.coordinate,
    ←geometry,contact]

theorem report :
    Window.Report (board a b) (!b) (Window.date (duration a)) ∧
    Window.Rhythm (board a b) (!b) 0 (date a) := by
  rw [←whenAt,←contact a b]
  exact Near.observation blank (show atTick [a,b]=duration a from rfl) (opening a b)

theorem fixed : Window.alarm.eventually (board a b) ↔ stops a b := by
  rw [(report a b).1.ever,stops,result]
  cases b <;> decide


theorem alarm : Column.detects (board a b) ↔ stops a b := by
  rw [(report a b).1.hears,stops,result]
  cases b <;> decide

theorem breakAt (t : Nat) :
    breaks (board a b) t ↔ stops a b ∧ t=date a := by
  rw [(report a b).2.first,stops,result]
  cases b <;> simp

theorem twoZeros (t : Nat) :
    Column.initialPair (board a b) t ↔ stops a b ∧ t+1=date a :=
  (Column.Heartbeat.pair_time (armed a b)).symm.trans (breakAt a b _)

theorem quiet (i : Nat) : run (board a true) i 2=pulse i := by
  rw [(report a true).2.quiet rfl,Column.Heartbeat.pattern]
  simp

theorem forever :
    (∀i,run (board a b) i 2=pulse i) ↔ ∀j,¬CTS.halted (machine a b j) := by
  cases b
  · apply iff_of_false _ (fun h => h _ (emptyAt a))
    intro h
    have v := ((breakAt a false _).mpr ⟨⟨_,emptyAt a⟩,rfl⟩).1
    apply Column.Heartbeat.incompatible v
    have p := v.1
    rw [h,h,pulse,pulse,show (date a-11)%11=date a%11 by omega]
  exact iff_of_true (quiet a) (active a)

end Rule30.ForwardLoom.Spark.Pocket
