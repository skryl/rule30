import Rule30.PentaTollEastStrikeGridPath

namespace Rule30.Penta.Toll.East.StrikeGrid
open HiddenTile
open ForwardLoom.B75
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
open Plan.Packed (join)
open HiddenTile.Fir (view)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650
open HiddenTile.Holly.Home (batchSame loadSame)
open Meter (spins spinCost spinApply)
open Routing.Op (Pins)
open StrikePort (Digit Register)

/-! Both launches have identical postprocessing. The first
launch sees the newly admitted bit. Seven spins produce the
reference launch regardless of the preceding value. -/

abbrev Flight (x y : Row) (b : Bool) :=
  Strike.Takes (run x 19) y (Strike.image 0 b) 36 72 7 (spins 34)
variable {x y : Row} {b : Bool} {i : StrikePort.Digit}

theorem first (h : Two.Feedback.Five.Held x (primary y) (StrikePort.state i)) :
    run x 19 (-8)=StrikePort.high i ∧ Flight x y (StrikePort.high i) := by
  have g : StrikePort.Loaded x (target y) i := h
  exact ⟨g.pulse.2,by decide,g.launch⟩

theorem fixed (h : Holly.Held x (marker y) 2) : Flight x y true := by
  have r := Holly.Held.step (a:=spins 7) (y:=target y) h
  rw [spinCost,spinApply,show Meter.rotated 7 2=Strike.image 0 true by decide] at r
  have q : Recurrent.frame x 7=Strike.dock (run x 19) 72 7 := by
    funext j
    rw [Recurrent.frame,Strike.dock,view,←run_add]
    congr 1 <;> omega
  rw [q] at r
  exact ⟨by decide,r⟩

theorem train (h : Flight x (Strike.pack cs y) b) :
    Strike.Region (run x 19) (14896+Strike.elapsed cs) (b=true) ∧
    Holly.Held (run x (14915+Strike.elapsed cs)) y
      (Strike.execute cs (Strike.startPhase 0 b)) := by
  have r : Strike.Region (run x 19) 14896 (b=true) :=
    h.region (by decide) (by decide) (by decide) (fun _ => rfl)
      (by cases b <;> decide) (by decide)
  have p : Holly.Held (run (run x 19) 14896) (Strike.pack cs y) (Strike.startPhase 0 b) := by
    have f := h.read (by rw [spinCost])
    rw [spinApply] at f
    exact f
  have a := Strike.extend (y:=y) cs r p
  rw [←run_add,←Nat.add_assoc] at a
  exact a

end Rule30.Penta.Toll.East.StrikeGrid
