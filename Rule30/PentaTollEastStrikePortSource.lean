import Rule30.PentaTollEastStrikePortAlarm

namespace Rule30.Penta.Toll.East.StrikePort
open HiddenTile
open ForwardLoom.B75
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
open Plan.Packed (join)
open HiddenTile.Fir (view)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650

/-! An ordinary eastern admission can supply the discovery
pulse at site −8 exactly nineteen ticks into the next turn. -/

def west := Duet.circuit Quartet.reset preload
def source (x : Row) := run x 69108 168
def digit (g b : Bool) : Digit := if g then (if b then 1 else 3) else (if b then 0 else 2)
def picked (x : Row) := digit (source x) (run x 69116 165)

theorem convert (g b : Bool) :
    Duet.destination (Duet.label g b)=state (digit g b) ∧ high (digit g b)=g :=
  by decide +revert +kernel

variable {x : Row} {a : Register} (h : Two.Feedback.Five.Held x west a)

include h in
theorem coupled : Loaded (run x 69537) target (picked x) := by
  have v := Duet.round (y:=preload) (Quartet.erased a) h
  rw [Duet.sensor,(convert _ _).1] at v
  exact v

include h in
theorem delivered :
    run x 69537 5=source x ∧ run x 69556 (-8)=source x ∧
    Strike.Base (run x 593825) 1 := by
  obtain ⟨v,z⟩ := (coupled h).pulse
  have r := (execute (coupled h)).2
  rw [picked,(convert _ _).2] at v z
  rw [←run_add] at z r
  exact ⟨v,z,r⟩

include h in
theorem report (t : Nat) :
    Strike.alarm.fires (run x (69537+t)) ↔ t=978 ∧ source x=true := by
  rw [run_add,allTicks (coupled h),picked,(convert _ _).2]

end Rule30.Penta.Toll.East.StrikePort
