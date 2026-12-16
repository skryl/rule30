import Rule30.MovingLinkRelay
import Rule30.MovingLinkRewind

/-! Reloading the literal two-control selector costs a clock break
at the previous station. Only the first 53 eastern cells are needed
for this obstruction, with either value of the more distant input. -/
namespace Rule30.MovingLink.Relay
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet Plan.Packed Rewind

private def panel (a : Bool) := join 1 41 0xbb3b07397b (word a false)

private def on := [91,84,78,74,69,51,39,26,22]
private def off := [91,84,78,74,69,59,55,43,38,33,29]

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000

private theorem onChecked : cert false 94 (panel true) on=true := by decide +kernel
private theorem offChecked : cert true 94 (panel false) off=true := by decide +kernel

variable {x : Row} {e : Int} {a b : Bool}

private theorem placed (h : Loaded x e 53 (word a b)) :
    Has x (e-41+1) 94 (panel a) := by
  have l : Has x (e-41+1) 41 0xbb3b07397b := by
    have g : ∀ i : Fin 41, (0xbb3b07397b:Nat).testBit i.val =
        ground 3 (40-i.val) := by decide +kernel
    intro i v
    rw [show e-41+1+↑i=e-↑(40-i:Nat) by omega,h.1]
    exact g ⟨i,v⟩
  have r : Loaded x e 53 (word a false) := h.take (by decide)
    (by cases a <;> cases b <;> decide +kernel)
  refine l.append (m:=53) (b:=word a false) ?_
  rw [show e-41+1+↑(41:Nat)=e+1 by omega]
  exact r.2

private theorem ahead (h : Loaded x e 53 (word a b)) : trace x e 3 3 := by
  have g : inspect (fun _ _ => true) 3 3 (word a b)=true := by
    cases a <;> cases b <;> decide +kernel
  exact h.clean (by decide) (inspected g e).1

theorem oldLate (h : Loaded (run x 12) e 53 (word false b)) :
    x (e-41)=true ∧ run x 13 (e-41)=false := by
  refine ⟨forced offChecked (placed h),?_⟩
  rw [show 13=12+1 by decide,run_add,((ahead h).1 1 (by decide)).1.west.current]
  decide

theorem oldEarly (h : Loaded (run x 10) e 53 (word true b)) :
    x (e-41)=false ∧ run x 13 (e-41)=true := by
  refine ⟨forced onChecked (placed h),?_⟩
  rw [show 13=10+3 by decide,run_add,(ahead h).2.west.current]
  decide

end Rule30.MovingLink.Relay
