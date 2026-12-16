import Rule30.PentaVeilEchoWindow
import Rule30.PentaMatchBoot

/-! The two public Veil examples defeat all purely periodic
moving-pattern alarms in this class on their bare source rows. The
external appointment, or the physical prepared receiver that changes
the row, is doing essential work. -/
namespace Rule30.Penta.Match.Echo
open Veil.Echo (Detector view sees Fits)
set_option Elab.async false
variable {clock : Nat}

def source (boot b : Bool) := if boot then Boot.raw b else raw b
def start (boot b : Bool) := if boot then Boot.phase b else phase b

theorem row (boot b : Bool) : source boot b=q.stream (start boot b) := by
  cases boot <;> simp only [source,start,Bool.false_eq_true,if_false,if_true]
  · exact actual b
  exact Boot.actual b

theorem parity (boot b : Bool) : start boot b%2=0 := by
  cases boot <;> cases b <;> decide

theorem shared (fit : Fits q clock) (boot boot' b b' : Bool) (i : Int)
    (cut cut' : Nat) (D : Veil.Echo.Detector) :
    sees (source boot b) i clock cut D ↔ sees (source boot' b') i clock cut' D := by
  rw [row,row]
  exact Veil.Echo.same fit ((parity boot b).trans (parity boot' b').symm) i cut cut' D

theorem blocked (fit : Fits q clock) (boot : Bool) (i : Int) (cut : Nat) (D : Veil.Echo.Detector) :
    ¬∀b : Bool, sees (source boot b) i clock cut D ↔ Halts CTS.next CTS.halted (initial b) := by
  intro g
  have h := (shared fit boot boot false true i cut cut D).mp ((g false).mpr ((halts false).mpr rfl))
  exact (by decide : true≠false) ((halts true).mp ((g true).mp h))

theorem standard (h : clock ∣ 64*143) : Fits q clock := by
  refine ⟨143,by decide,?_⟩
  rw [stepSize]
  exact h

theorem catchesAgain (fit : Fits q clock) (boot : Bool) (i : Int)
    (t cut : Nat) (D : Veil.Echo.Detector)
    (h : D (t%clock) (view (source boot false) i t)) :
    sees (source boot true) i clock cut D :=
  (shared fit boot boot false true i t cut D).mp ⟨t,Nat.le_refl _,h⟩

end Rule30.Penta.Match.Echo
