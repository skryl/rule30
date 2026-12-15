import Rule30.ForwardLoomSparkSimulation
import Rule30.WatchHeadCanalNearPack

/-! The compact two-counter key on the same moving empty-tape tap.
Changing the receiver geometry preserves the entire sender trajectory. -/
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

def atTick (w : Word) := ticks (recover w.length)
def device := Near.trim code atTick

private theorem tail : ∀k,code.right.read k=false := by
  intro k
  change Watched.code.right.read k=false
  simp [Watched.code,Period.read]

variable (n : Nat) {w : Word} {j i : Nat}

theorem appointment (l : w.length=size n) : atTick w=ticks n := by
  rw [atTick,l,recovers]

theorem layout (l : w.length=size n) :
    device.row w=Near.slide (ticks n) (code.row w) :=
  Near.compact tail (appointment n l) (Near.activate _ (opening n _ l))

theorem historyAt (a : live program w i) (h : w.length=size n) (l : i≤index n) :
    run (device.row w) (stamp n w i) (point n w i-↑(Near.saved (ticks n)))=true ↔
      CTS.halted (state program w i) := by
  rw [layout n h,Near.moves,Near.slide,Int.sub_add_cancel]
  exact history n a h l

theorem terminalPin :
    point n (full n) (index n)-↑(Near.saved (ticks n))=Window.pin (ticks n) := by
  rw [terminalPoint,key,geometry]
  have a := Near.sensor (ticks n)
  rw [Cable.Oscillator.coordinate] at a
  omega

theorem contact (l : j≤n+1) :
    run (device.row (input n j)) (ticks n) (Window.pin (ticks n))=true ↔ j=n+1 := by
  rw [layout n (width n l),Near.moves,Near.slide,Near.sensor,Cable.Oscillator.coordinate,
    ←geometry]
  exact pin n l

theorem reportAt (l : j≤n+1) :
    let x := device.row (input n j)
    let v := release n (input n j) (key n)
    Window.Report x v (Window.date (ticks n)) ∧ Window.Rhythm x v 0 (Near.due (ticks n)) :=
  Near.observation tail (appointment n (width n l)) (opening n _ (width n l))

end Rule30.ForwardLoom.Spark.Source.Short
