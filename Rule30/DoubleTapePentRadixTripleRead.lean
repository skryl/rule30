import Rule30.DoubleTapePentRadixTriplePath

/-! Three live command slots followed by the first data cell.
The leading command can also be changed on its own. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Triple
open Hub (first second third replace)
open Seven (rotate)
open Opcode (block action)
open Commands (Slot Issued)
open Fir (view)
open Recurrent (frame)

variable {x y : Row} {i : Value} {z : Int} {o : Op}

theorem forceSlot (g : Slot x z (link y) i) (b : Bool) :
    Slot (run (replace x z b) 1027) (z-474) y (rotate (action i b)) := by
  have h := Held.step (a:=linkCode) (y:=block y) (g.force b)
  rw [link_cost,link_act] at h
  have a := (Opcode.prepare (y:=y) h).active
  have e (w : Row) :
      Opcode.edge (frame (frame (frame (view w (z+1)) 6) 54) 18)=
        view (run w 1027) (z-474+1) := by
    have u (r : Row) : Opcode.edge r=frame r 1 := by
      funext j
      rw [Opcode.edge,view,frame]
      congr 1 <;> omega
    rw [u,←Recurrent.frame_add,←Recurrent.frame_add,←Recurrent.frame_add]
    funext j
    rw [frame,Fir.view_run,view,view]
    congr 1 <;> omega
  rwa [e] at a

theorem nextSlot (g : Slot x z (link y) i) :
    Slot (run x 1027) (z-474) y (rotate i) := by
  have h := forceSlot g (first i)
  rwa [g.same,Opcode.action_first] at h

structure Scan (x : Row) (o : Op) (y : Row) (a b c : Bool) : Prop where
  one : Issued (run x 60242) 4289 (link (link (tapeA o y))) a
  two : Issued (run x 61269) 3815 (link (tapeA o y)) b
  three : Issued (run x 62296) 3341 (tapeA o y) c

theorem Round.one (g : Round x i o y) : Slot (run x 60242) 4289 (link (link (tapeA o y))) i := by
  have h := Held.step (a:=front) (y:=block (link (link (tapeA o y)))) (Station.Round.arrival g)
  change Held _ _ (apply front (entering i)) at h
  rw [start_cost,start_act] at h
  have s := (Opcode.prepare (y:=link (link (tapeA o y))) h).active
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
  rwa [e] at s

theorem Round.two (g : Round x i o y) : Slot (run x 61269) 3815 (link (tapeA o y)) (rotate i) := by
  have h := nextSlot (y:=link (tapeA o y)) g.one
  rwa [←run_add] at h

theorem Round.three (g : Round x i o y) :
    Slot (run x 62296) 3341 (tapeA o y) (rotate (rotate i)) := by
  have h := nextSlot (y:=tapeA o y) g.two
  rwa [←run_add] at h

theorem Round.scan (g : Round x i o y) : Scan x o y (first i) (second i) (third i) := by
  rw [←(Seven.rotated i).1,←(Seven.rotated i).2.1]
  exact ⟨g.one.issue,g.two.issue,g.three.issue⟩

def InA (x : Row) (i : Value) (o : Op) (y : Row) (u : Bool) :=
  Pair.Input x 2863 (Seven.stage afterA (tapeB o y)) (pickA o.mix i) u

theorem arrive (g : Slot x 3341 (tapeA o y) (rotate (rotate i))) :
    InA (run x 1027) i o y o.u := by
  have h := Opcode.Active.returns g
  have a := Held.step (a:=beforeA o.mix) (y:=Tally.gate o.u (Seven.stage afterA (tapeB o y))) h
  rw [preA,inA] at a
  have q := Tally.emit (v:=o.u) (i:=pickA o.mix i) (y:=Seven.stage afterA (tapeB o y)) a
  have e : frame (frame (frame (view x (3341+1)) 6) 55) 18=view (run x 1027) (2863+5) := by
    rw [←Recurrent.frame_add,←Recurrent.frame_add]
    funext j
    rw [frame,Fir.view_run,view,view]
    congr 1 <;> omega
  rwa [e] at q

def changed (x : Row) (h : Bool) := replace (run x 60242) 4289 h

theorem Round.changed (g : Round x i o y) (b : Bool) :
    InA (run (Triple.changed x b) 3081) (action i b) o y o.u := by
  have h := forceSlot (y:=link (tapeA o y)) g.one b
  have t := nextSlot (y:=tapeA o y) h
  have q := arrive (i:=action i b) (x:=run (run (Triple.changed x b) 1027) 1027) (o:=o) (y:=y) t
  rwa [←run_add,←run_add] at q

theorem Round.inA (g : Round x i o y) : InA (run x 63323) i o y o.u := by
  have h := arrive g.three
  rwa [←run_add] at h

end Rule30.HiddenTile.Holly.Home.Radix.Triple
