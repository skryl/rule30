import Rule30.QueueDialPinResult
import Rule30.QueueDialTintResult

/-! Every seed starts on the same comoving orbit. Any unscheduled test of a comoving row, even with its whole future available, is monotone in the starting age. Two raw inputs to the fixed table give the opposite order. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin
open Pulse (Word)
open Ruler (frame)
open Fast (Clock)
set_option Elab.async false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

theorem shiftedSeed (w : Word) (t : Nat) :
    frame (seed w) t=frame single (body w+t) := (Ruler.add ..).symm

def future (x : Row) (s : Nat) := fun t => frame x (s+t)

theorem suffix {u v : Word} (h : body u≤body v) (t : Nat) :
    future (seed v) t=future (seed u) (body v-body u+t) := by
  funext s
  simp only [future,shiftedSeed]
  exact congrArg (frame single) (show body v+(t+s)=body u+(body v-body u+t+s) by omega)

theorem order : body Tint.endlessWord<body Tint.finiteWord := by decide

theorem apart :
    halts Penta.Fixed.source Tint.finiteWord ∧ ¬halts Penta.Fixed.source Tint.endlessWord := by
  have e : Tint.output Penta.Fixed.source Tint.finiteWord=Tint.output Penta.Fixed.source Tint.endlessWord ∧
      Tint.fires Penta.Fixed.source Tint.finiteWord ∧ ¬Tint.fires Penta.Fixed.source Tint.endlessWord :=
    Tint.mismatch (Penta.Five.payload DoubleRelay.Bobbin.Universal.program)
  have f (w : Word) : halts Penta.Fixed.source w ↔ Tint.fires Penta.Fixed.source w :=
    (empties ..).trans (Tint.complete ..).symm
  exact ⟨(f _).mpr e.2.1,fun g => e.2.2 ((f _).mp g)⟩

theorem ungated :
    ¬∃test : Nat → (Nat → Row) → Prop,∀w : Word,
      (∃t,test w.length (future (seed w) t)) ↔ halts Penta.Fixed.source w := by
  rintro ⟨test,g⟩
  obtain ⟨t,h⟩ := (g Tint.finiteWord).mpr apart.1
  rw [suffix (Nat.le_of_lt order)] at h
  exact apart.2 ((g Tint.endlessWord).mp ⟨_,h⟩)

theorem anywhere :
    ¬∃test : Row → Prop,∀w : Word,
      (∃t,test (frame (seed w) t)) ↔ halts Penta.Fixed.source w := by
  rintro ⟨test,g⟩
  apply ungated
  refine ⟨fun _ r => test (r 0),fun w => ?_⟩
  simp only [future,Nat.add_zero]
  exact g w

end Rule30.Rotor.Front.Pair.Compass.Queue.Dial.Pin
