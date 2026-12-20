import Rule30.GridRevisitPhaseForkWakeSubtractHoldEpochRead
import Rule30.LampStopBorrowDockPlan

/-!
One stationary all-time alarm and the whole residual countdown on the
same orbit. Only the first test goes into the serial program. Every
later unary time digit and the independent payload survive. A one-cell
replacement of the first test has certified consequences on both paths.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Alarm
open LampStop.Borrow
open Script (Job ticks code)
open HiddenTile.Register (detector)
open HiddenTile.Relay (put)
open HiddenTile.Restart (Past)
open Dense (mark)
open Diagonal.Packets (readAt)
set_option maxHeartbeats 3000000

def endAt (t : Nat) (v : List Job) := mark t+ticks v+1
def input (t : Nat) (v : List Job) := Landing.wire (endAt t v) (code v)
def origin (t : Nat) (v : List Job) := Landing.origin (endAt t v)
def control (t : Nat) (v : List Job) := origin t v-↑(mark t)+1
def row (x : Row) (j : Int) (p t : Nat) (v : List Job) :=
  load x j p t (input t v) (origin t v)

variable {x : Row} {j : Int} {p t k : Nat} {c : Bool}

theorem plan (h : Fetch.Signal x j p (t+34*(8*k)) c) (v : List Job) :
    Landing.Plan (run (row x j p t v) (mark t)) (origin t v-↑(mark t))
      (decide (0<k)) v (endAt t v) := by
  obtain ⟨a,b⟩ := Epoch.read h (input t v) (origin t v)
  constructor
  · funext n
    rw [show origin t v-↑(mark t)-1=origin t v-1-↑(mark t) by omega,
      LampStop.Borrow.later,row,a]
    rfl
  rw [show origin t v-↑(mark t)+1=origin t v+1-↑(mark t) by omega,
      LampStop.Borrow.later,Nat.add_zero]
  exact b

theorem fixed (h : Fetch.Signal x j p (t+34*(8*k)) c) (v : List Job) :
    Past (row x j p t v) (Landing.limit (endAt t v) (endAt t v)) := by
  obtain ⟨a,b⟩ := Epoch.read h (input t v) (origin t v)
  have e : Landing.Boundary (row x j p t v) (endAt t v) (endAt t v)
      (Script.value (decide (0<k)) v) := Landing.end_state a b rfl rfl
  exact e.past

theorem alarm (h : Fetch.Signal x j p (t+34*(8*k)) c) (v : List Job) (s : Nat) :
    detector.fires (run (row x j p t v) s) ↔
      s=Dock.date (endAt t v) ∧ Script.value (decide (0<k)) v=true := by
  obtain ⟨a,b⟩ := Epoch.read h (input t v) (origin t v)
  exact Landing.script a b rfl rfl s

theorem together (h : Fetch.Signal x j p (t+34*(8*k)) c) (v : List Job) :
    let y := row x j p t v
    let i := control t v
    (∀m,m≤k → run y (date t m) (i+272*↑m)=decide (m<k)) ∧
    run y (date t k+14) (i+272*↑k+14)=c ∧
    ∀s,detector.fires (run y s) ↔
      s=Dock.date (endAt t v) ∧ Script.value (decide (0<k)) v=true := by
  refine ⟨?_,?_,alarm h v⟩
  · intro m l
    rw [show control t v+272*↑m=site (origin t v) t m+1 by unfold control site;omega]
    exact (Epoch.countdown h (input t v) (origin t v) l).2
  rw [show control t v+272*↑k+14=site (origin t v) t k+15 by unfold control site;omega]
  exact (Epoch.payload h (input t v) (origin t v)).2

theorem edit (h : Fetch.Signal x j p (t+34*(8*k)) c) (v : List Job) (b : Bool) :
    let y := run (row x j p t v) (mark t)
    let i := control t v
    let z := put y i b
    y i=decide (0<k) ∧
    run z (272*k+14) (i+272*↑k+14)=(c ^^ decide (0<k) ^^ b) ∧
    ∀s,detector.fires (run z s) ↔ s+mark t=Dock.date (endAt t v) ∧ Script.value b v=true := by
  refine ⟨Epoch.register h (input t v) (origin t v),?_,?_⟩
  · rw [show control t v+272*↑k+14=site (origin t v) t k+15 by unfold control site;omega]
    exact Epoch.change h _ _ b
  intro s
  exact ((plan h v).write b).detect (k:=mark t) (by unfold origin Landing.origin endAt;omega)
    (by unfold endAt;omega) s

end Rule30.Grid.Revisit.PhaseCounter.Fork.Wake.Subtract.Delay.Hold.Epoch.Alarm
