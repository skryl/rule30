import Rule30.DoubleTapePentRadixTripleStreamPath

/-! The first high opcode bit is the enable. Changing just that bit
before any literal arrives preserves both incoming data fields. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple.Burst
open Hub (first)
open Fir (view)
open Seven (rotate)
open Recurrent (frame)
open Commands (Slot)

def In1 (x y : Row) (g : Gate) (h u v : Bool) :=
  Pair.Input x 2863 (Seven.stage post1 (tail2 g v y)) (pinA h) u
def In2 (x y : Row) (g : Gate) (h u v : Bool) :=
  Pair.Input x 1921 (Seven.stage post2 (tail3 g (Seven.close y))) (pinB h u) v
def In3 (x y : Row) (g : Gate) (h u v : Bool) :=
  Pair.Input x 979 (Seven.stage (post3 g) (Seven.close y)) (pinC h u v) false

variable {x y : Row} {i : Value} {g : Gate} {d : Data}

theorem Visit.first (s : Visit x i g d y) :
    Slot (run x 60242) 4289 (link (link (tail1 g d y))) i := by
  have h := Held.step (a:=front) (y:=Opcode.block (link (link (tail1 g d y)))) (Station.Round.arrival s)
  change Held _ _ (apply front (entering i)) at h
  rw [start_cost,start_act] at h
  have t := (Opcode.prepare (y:=link (link (tail1 g d y))) h).active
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

theorem enter (s : Slot x 3341 (tail1 g d y) (rotate (rotate i))) :
    In1 (run x 1027) y g (first i) d.1 d.2 := by
  have h := Opcode.Active.returns s
  have a := Held.step (a:=pre1) (y:=Tally.gate d.1 (Seven.stage post1 (tail2 g d.2 y))) h
  change Held _ _ (apply pre1 (input i)) at a
  rw [sizes.1,enter1] at a
  have q := Tally.emit (v:=d.1) (i:=pinA (first i)) (y:=Seven.stage post1 (tail2 g d.2 y)) a
  have e : frame (frame (frame (view x (3341+1)) 6) 55) 18=view (run x 1027) (2863+5) := by
    rw [←Recurrent.frame_add,←Recurrent.frame_add]
    funext j
    rw [frame,Fir.view_run,view,view]
    congr 1 <;> omega
  rwa [e] at q

theorem Visit.alter (s : Visit x i g d y) (b : Bool) :
    In1 (run (changed x b) 3081) y g (Hub.first (Opcode.action i b)) d.1 d.2 := by
  have h := forceSlot (y:=link (tail1 g d y)) s.first b
  have t := nextSlot (y:=tail1 g d y) h
  have q := enter (i:=Opcode.action i b) (x:=run (run (changed x b) 1027) 1027)
    (g:=g) (d:=d) (y:=y) t
  rwa [←run_add,←run_add] at q

theorem Visit.arrived (s : Visit x i g d y) :
    In1 (run x 63323) y g (Hub.first i) d.1 d.2 := by
  have h := s.alter (Hub.first i)
  rwa [changed,s.first.same,Opcode.action_first,←run_add] at h

end Rule30.HiddenTile.Holly.Home.Radix.Triple.Burst
