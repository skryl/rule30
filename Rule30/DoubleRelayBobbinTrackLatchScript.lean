import Rule30.DoubleRelayBobbinTrackLatchEmitter
import Rule30.DoubleRelayBobbinScriptCost

/-! The eighteen-state script interpreter also admits a persistent
alarm. Both the interpreted program and the initial state are
written on a finite tape for a single fixed source. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Latch.Script
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

def alphabet := Bobbin.Script.alphabet
def controller := Bobbin.Script.machine
def P := strip alphabet controller
def program := table P
def encoding := Queue.code program

theorem eight : program.size=8 := rfl
theorem blank : encoding.left.bits=[false] ∧ encoding.right.bits=[false] := ⟨rfl,rfl⟩

variable {n : Nat} (p : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

def cells := Bobbin.Script.cells p s
def word := input alphabet controller (cells p s)
def tape := Weave.input (word p s)
def board := encoding.row (tape p s)

theorem correct : Emitter P (word p s) (Halts (Two.step p) (Two.stopped p) s) := by
  obtain ⟨safe,h⟩ := Bobbin.Script.Deck.correct Bobbin.Script.program (Bobbin.Script.initial p s)
  exact emitter alphabet controller (Bobbin.Script.Deck.nonempty Bobbin.Script.program)
    (Bobbin.Script.Deck.present (Bobbin.Script.initial p s)) safe (h.trans (Bobbin.Script.correct p s))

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

end Rule30.DoubleRelay.Bobbin.Track.Latch.Script
