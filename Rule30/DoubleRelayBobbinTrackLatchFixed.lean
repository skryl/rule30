import Rule30.DoubleRelayBobbinTrackLatchEmitter
import Rule30.DoubleRelayBobbinTrackFixed

/-! Fix the universal two-counter interpreter before choosing the
simulated finite table or its registers. The long appendant, the
moving Queue encoding and all reader parameters stay fixed. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Fixed
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

def alphabet := Weave.Counter.Small.symbols Universal.size
def controller := Weave.Counter.Small.machine Universal.program
def P := strip alphabet controller
def program := table P
def encoding := Queue.code program

theorem eight : program.size=8 := rfl
theorem blank : encoding.left.bits=[false] ∧ encoding.right.bits=[false] := ⟨rfl,rfl⟩

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

def cells := Weave.Counter.Small.input (Universal.initial p s)
def word := input alphabet controller (cells p s)
def tape := Weave.input (word p s)
def board := encoding.row (tape p s)

theorem correct : Emitter P (word p s) (Halts (Two.step p) (Two.stopped p) s) := by
  obtain ⟨safe,h⟩ := Weave.Counter.Small.correct Universal.program (Universal.initial p s)
  exact emitter alphabet controller (Weave.Counter.Small.nonempty Universal.program)
    (Weave.Counter.Small.present (Universal.initial p s)) safe (h.trans (Universal.fixed p s))

theorem moving :
    (∃n t,Contact.sensor (Queue.data program).length (board p s) n t) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (correct p s).moving

theorem recurring :
    (∃n,∀j,Sensor.visible P (word p s) (n+j) ↔ j%40=0) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (correct p s).recurring

theorem detector (retry : Nat → Nat) (keep : Nat → Bool) (fair : Fair keep) (n : Nat) :
    (∃j,n≤j ∧ Alarm (report (read P (word p s) retry) keep) j) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (correct p s).missed retry keep fair n

end Rule30.DoubleRelay.Bobbin.Track.Latch.Fixed
