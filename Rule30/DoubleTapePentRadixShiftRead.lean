import Rule30.DoubleTapePentRadixShiftPath

/-! Two separately issued commands set the head and the occupancy
flag before either data bit arrives. The first is also steerable
on its own without touching the stream. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Shift
open Hub (first second)
open Fir (view)
open Seven (rotate)
open Recurrent (frame)
open Commands (Slot)

def In1 (x y : Row) (h j u v : Bool) :=
  Pair.Input x 2863 (Seven.stage post1 (tail2 v y)) (pinA h j) u
def In2 (x y : Row) (h j u v : Bool) :=
  Cell.Contact (view x (1921+5)) (Seven.stage post2 (tail3 (Seven.close y))) (pinB h j u) v
def In3 (x y : Row) (h j u v : Bool) :=
  Pair.Input x 979 (Seven.stage post3 (Seven.close y)) (pick h j u v) false

variable {x y : Row} {i : Value} {d : Data}

theorem Visit.first (s : Visit x i d y) :
    Slot (run x 60242) 4289 (link (link (tail1 d y))) i := by
  have h := Held.step (a:=front) (y:=Opcode.block (link (link (tail1 d y)))) (Station.Round.arrival s)
  change Held _ _ (apply front (entering i)) at h
  rw [start_cost,start_act] at h
  have t := (Opcode.prepare (y:=link (link (tail1 d y))) h).active
  have e : Opcode.edge (frame (frame (view (run x 59241) 4752) 58) 18)=
      view (run x 60242) 4290 := by
    have u (r : Row) : Opcode.edge r=frame r 1 := by
      funext j
      rw [Opcode.edge,view,frame]
      congr 1 <;> omega
    rw [u,←Recurrent.frame_add,←Recurrent.frame_add]
    funext j
    rw [frame,Fir.view_run,←run_add,view,view]
    congr 1 <;> omega
  rwa [e] at t

theorem Visit.second (s : Visit x i d y) :
    Slot (run x 61269) 3815 (link (tail1 d y)) (rotate i) := by
  have h := nextSlot (y:=link (tail1 d y)) s.first
  rwa [←run_add] at h

theorem Visit.third (s : Visit x i d y) :
    Slot (run x 62296) 3341 (tail1 d y) (rotate (rotate i)) := by
  have h := nextSlot (y:=tail1 d y) s.second
  rwa [←run_add] at h

theorem enter (s : Slot x 3341 (tail1 d y) (rotate (rotate i))) :
    In1 (run x 1027) y (first i) (second i) d.1 d.2 := by
  have h := Opcode.Active.returns s
  have a := Held.step (a:=pre1) (y:=Tally.gate d.1 (Seven.stage post1 (tail2 d.2 y))) h
  change Held _ _ (apply pre1 (input i)) at a
  rw [sizes.1,enter1] at a
  have q := Tally.emit (v:=d.1) (i:=pinA (first i) (second i)) (y:=Seven.stage post1 (tail2 d.2 y)) a
  have e : frame (frame (frame (view x (3341+1)) 6) 55) 18=view (run x 1027) (2863+5) := by
    rw [←Recurrent.frame_add,←Recurrent.frame_add]
    funext j
    rw [frame,Fir.view_run,view,view]
    congr 1 <;> omega
  rwa [e] at q

theorem Visit.alter (s : Visit x i d y) (b : Bool) :
    In1 (run (changed x b) 3081) y (Hub.first (Opcode.action i b)) (Hub.second (Opcode.action i b)) d.1 d.2 := by
  have h := forceSlot (y:=link (tail1 d y)) s.first b
  have t := nextSlot (y:=tail1 d y) h
  have q := enter (i:=Opcode.action i b) (x:=run (run (changed x b) 1027) 1027)
    (d:=d) (y:=y) t
  rwa [←run_add,←run_add] at q

theorem Visit.arrived (s : Visit x i d y) :
    In1 (run x 63323) y (Hub.first i) (Hub.second i) d.1 d.2 := by
  have h := s.alter (Hub.first i)
  rwa [changed,s.first.same,Opcode.action_first,←run_add] at h

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Shift
