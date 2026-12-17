import Rule30.BobbinChorusPreamble

/-! The thirteen choices below are fixed words. Only the westernmost cell changes at a hit. -/
namespace Rule30.ForwardLoom.Bobbin.Fifo.Chorus
open HiddenTile.Ivy.Fifo (Word line)
open Rotor.Front.Pair.Compass
open Queue.Fast (Clock Top)
open Queue.Binary (age body)
open Queue.Tower.Sentry.Canal hiding First first
open Watched.Control.Motion.Vault.Ray (walk)
open Ruler (frame)
open Crossing (pin due point physical)
open Echo (actual carrier site tick)
set_option Elab.async false
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

variable {x y : Row} {w : Word} {i j k m n p r s t d : Nat}

def normal (c : Fin 13) (j : Fin 8) := ground (4+c.val) (11-j.val)
def signal (c : Fin 13) (j : Fin 8) := normal c j ^^ decide (j.val=0)
def detector (c : Fin 13) : Detector := ⟨-11,List.ofFn (signal c),by simp⟩
def reports (c : Fin 13) (z : Nat → Row) (d : Nat) :=
  (detector c).fires (z d) ∧ ∀ t,t<d → ¬(detector c).fires (z t)

theorem codes :
    ∀ c : Fin 13, ∀ j : Fin 8, signal c j =
      (([79,242,29,39,250,8,30,160,179,158,225,49,216] : List Nat)[c.val]'c.isLt).testBit j.val :=
  by decide +kernel

theorem fires (c : Fin 13) (x : Row) :
    (detector c).fires x ↔ ∀ j : Fin 8,x (-11+↑j.val)=signal c j := by
  constructor
  · intro h j
    have g := h ⟨j.val,by simp [detector]⟩
    simpa only [detector,List.get_eq_getElem,List.getElem_ofFn] using g
  intro h j
  simpa only [detector,List.get_eq_getElem,List.getElem_ofFn] using
    h ⟨j.val,by simpa only [detector,List.length_ofFn] using j.isLt⟩

theorem nonzero :
    ∀ c : Fin 13, ¬∀ j : Fin 8, false=signal c j := by decide +kernel

theorem noEarly :
    ∀ s : Fin 49, 0<s.val → ∀ c : Fin 13, ¬∀ j : Fin 8,
      (walk seed (48-s.val)).testBit (s.val+j.val) = signal c j := by decide +kernel

theorem noLate :
    ∀ u c : Fin 13, ¬∀ j : Fin 8, normal u j = signal c j := by decide +kernel

end Rule30.ForwardLoom.Bobbin.Fifo.Chorus
