import Rule30.CopperWarpBracket

/-! A one-instruction local witness for every active configuration of the eight-phase compiler. Completeness here requires any nonhalting successor to continue forever. -/
namespace Rule30.Copper.Warp
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Rotor.Front.Pair.Compass hiding base ray
open Queue.Fast (Clock raw shape)
open Queue.Flare (Base inspect interior)
open Queue.Binary (age parse elapsed)
open Queue.Flare.Focus.Path (live)
open Ruler (frame)
open HiddenTile.Ivy.Fifo (Word)
open ForwardLoom.Toggle (join ray plain)
open Queue.Dial
set_option Elab.async false
open DoubleRelay.Bobbin
open Weave.Counter (Program Cell controller width chosen pack order stopping jump Fits)
set_option maxRecDepth 4096
variable {Q : Type}

namespace Assembly
variable (y : Assembly Q)

theorem generatedParse (j : Nat) (v : Word) :
    parse y.arm.rig.runner (raw y.table).length
      (frame y.arm.row (y.arm.rig.visit y.steps)) j v=true ↔
    y.steps=j ∧ v=Weave.input y.fresh := by
  have h : live y.table y.initial y.steps := fun i b => y.ongoing i (by have := y.window;omega)
  have d := (y.arm.rig.parseAt _ h).2 j v
  change _ ↔ y.steps=j ∧ v=(Queue.Flare.Focus.Path.state y.table y.initial y.steps).tape at d
  rw [y.generation.1] at d
  exact d

theorem alarm :
    (Two.stopped y.p (Two.step y.p y.s) → Weft.onset y.arm.row (y.arm.rig.span+15)) ∧
    (¬Two.stopped y.p (Two.step y.p y.s) → ¬Weft.detects y.arm.row) := by
  have a := y.arm.detect y.register
  exact ⟨fun h => a.1 (y.marked.mpr h),fun h => a.2 (Bool.eq_false_iff.mpr (mt y.marked.mp h))⟩

theorem exactHit : Weft.detects y.arm.row ↔ Two.stopped y.p (Two.step y.p y.s) :=
  ⟨fun h => y.marked.mp (by
    cases e : y.output
    · exact False.elim ((y.arm.detect y.register).2 e h)
    rfl),fun h => ⟨_,(y.alarm.1 h).1⟩⟩

theorem sound :
    Weft.detects y.arm.row → Halts CTS.next CTS.halted (CTS.initial y.table y.initial) :=
  fun h => y.correct.mpr ⟨1,y.exactHit.mp h⟩

theorem contrast :
    (Skein.report y.arm.edited ↔ ¬Weft.detects y.arm.row) ∧
    (∀m v,¬parse y.arm.rig.runner m (y.arm.frameEdit y.last) y.last v=true) ∧
    (∃v,parse y.arm.rig.runner (raw y.table).length
      (frame y.arm.row (y.arm.rig.visit y.last)) y.last v=true) := by
  refine ⟨?_,y.arm.veto y.last y.ongoing (by have := y.early;have := y.arm.after;omega)
    (y.candidate _),?_⟩
  · rw [y.arm.toggled y.register,y.exactHit,←y.marked,Bool.eq_false_iff]
  exact ⟨_,((y.arm.rig.parseAt y.last y.ongoing).2 y.last _).mpr ⟨rfl,rfl⟩⟩

theorem definitive
    (h : ¬Two.stopped y.p (Two.step y.p y.s) →
      ¬Halts (Two.step y.p) (Two.stopped y.p) y.s) :
    Weft.detects y.arm.row ↔ Halts CTS.next CTS.halted (CTS.initial y.table y.initial) :=
  ⟨y.sound,fun a => y.exactHit.mpr (Classical.byContradiction fun b => h b (y.correct.mp a))⟩

end Assembly

end Rule30.Copper.Warp
