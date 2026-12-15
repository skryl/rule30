import Rule30.ForwardLoomSparkShort

/-! With no time limit, running forever and oscillating forever
are equivalent on this input promise. On exhaustion the physical
break is determined by the same moving empty-tape test. -/
namespace Rule30.ForwardLoom.Spark.Source.Short
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Pulse (Word)
open Rotor.Front.Pair.Compass.Queue (launch)
open Column.Heartbeat (pulse breaks lost)
open Two.Feedback.Five.Watch
open SparseTag.Tide (Near.trim Near.slide Near.due Near.saved)
open SparseTag.Tide
open Focus.Path (state live)
set_option maxRecDepth 5000
open Rotor.Front.Pair.Compass.Ring.Peak.Color (regular)

variable (n : Nat) {j : Nat}

def hears (w : Word) := ∃u,lost (device.row w) u

theorem event (l : j≤n+1) : hears (input n j) ↔ j=n+1 := by
  have p := Window.armed (Near.gateShift (Near.activate _ (opening n _ (width n l))))
  rw [←layout n (width n l)] at p
  exact (Column.Heartbeat.local_test p).trans ((reportAt n l).1.hears.trans (pin n l))

theorem correct (l : j≤n+1) : hears (input n j) ↔ stops (input n j) :=
  (event n l).trans (classification n l).symm

theorem fixed (l : j≤n+1) :
    Window.alarm.eventually (device.row (input n j)) ↔ stops (input n j) :=
  (reportAt n l).1.ever.trans ((pin n l).trans (classification n l).symm)

theorem firstLost (l : j≤n+1) (u : Nat) :
    breaks (device.row (input n j)) u ↔ j=n+1 ∧ u=Near.due (ticks n) := by
  rw [(reportAt n l).2.first,pin n l]

theorem silence (l : j<n+1) (i : Nat) :
    run (device.row (input n j)) i 2=pulse i := by
  have e := Nat.le_of_lt l
  have r := Bool.eq_false_iff.mpr (fun q => Nat.ne_of_lt l ((pin n e).mp q))
  rw [(reportAt n e).2.quiet r,Column.Heartbeat.pattern]
  simp

theorem perpetual (l : j≤n+1) :
    let w := input n j
    let x := device.row w
    (Column.Heartbeat.intact x ↔ ∀i,¬CTS.halted (state program w i)) ∧
    ((∀i,run x i 2=pulse i) ↔ ¬stops w) := by
  dsimp only
  have p := Window.armed (Near.gateShift (Near.activate _ (opening n _ (width n l))))
  rw [←layout n (width n l)] at p
  have e : Column.Heartbeat.intact (device.row (input n j)) ↔ ¬stops (input n j) := by
    rw [Column.Heartbeat.exact_clock p,←Column.Heartbeat.event p,←correct n l];rfl
  constructor
  · rw [e];exact not_exists
  rw [stops,classification n l]
  rcases Nat.eq_or_lt_of_le l with rfl|h
  · have g := (firstLost n l _).mpr ⟨rfl,rfl⟩
    apply iff_of_false _ (by simp)
    intro b
    apply Column.Heartbeat.incompatible g.1
    have a := g.1.1
    rw [b,b,pulse,pulse,show (Near.due (ticks n)-11)%11=Near.due (ticks n)%11 by omega]
  exact iff_of_true (silence n h) (Nat.ne_of_lt h)

theorem hard : ¬regular hears := nonregular _ (by decide : 0<1) (fun k _ _ => event k)

end Rule30.ForwardLoom.Spark.Source.Short
