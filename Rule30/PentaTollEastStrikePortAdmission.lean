import Rule30.PentaTollEastStrikePortChart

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

/-! The negative-site input of Strike is produced by ordinary
Rule 30 evolution, without editing the row at the contact tick. -/

open Holly (batch)
open Ivy.Bud (Stored)

variable {x y : Row} {i : Digit}

def Loaded (x y : Row) (i : Digit) :=
  Two.Feedback.Five.Held x (batch lead y) (state i)

theorem Loaded.middle (h : Loaded x y i) :
    Stored (Recurrent.frame x 1) (batch (13682::Strike.second) y) (count i) (word i) := by
  have p : [89832].all Holly.guard=true := by simp [guards.1]
  exact Holly.route p (x:=x) (y:=batch (13682::Strike.second) y)
    ⟨h.base,h.data⟩ (paths i).1

theorem Loaded.pulse (h : Loaded x y i) :
    x 5=high i ∧ run x 19 (-8)=high i := by
  have a := h.middle
  obtain ⟨f,_⟩ := Routing.Op.readied (Holly.shielded guards.2) a.base
  have z : Has (Recurrent.frame x 1) (-19) 19 13682 := f
  have b := (z.append a.word).after (m:=12) 6 (by have := (actual i).2.1;omega) 11 (by decide)
  have u : Recurrent.frame x 1=view (run x 13) (-6) := by
    funext j
    rw [Recurrent.frame,view]
    congr 1 <;> omega
  rw [u,Fir.view_run,view,←run_add] at b
  exact ⟨(h.data 5 (by decide)).symm.trans (actual i).1,b.symm.trans (actual i).2.2⟩

theorem Loaded.launch (h : Loaded x y i) :
    Holly.Held (view (run (run x 19) 72) (-42)) y (Strike.image 0 (high i)) := by
  have p : (13682::Strike.second).all Holly.guard=true := by
    simp [guards.2,Strike.guards.2.2]
  have a := Holly.route p h.middle (paths i).2
  have r : Recurrent.frame (Recurrent.frame x 1) (13682::Strike.second).length=
      view (run (run x 19) 72) (-42) := by
    rw [←Recurrent.frame_add,←run_add]
    funext j
    rw [Recurrent.frame,view,show (13682::Strike.second).length=6 by decide]
    congr 1 <;> omega
  rwa [r] at a

end Rule30.Penta.Toll.East.StrikePort
