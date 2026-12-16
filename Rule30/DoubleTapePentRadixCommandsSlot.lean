import Rule30.DoubleTapePentRadixCommands

/-! A reusable interface for two adjacent writers. Every physical
high-bit replacement receives a whole, canonical lower program.
The next writer sees the resulting state after 1,326 ticks. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Commands
open Opcode (Active action dest block trail)
open Hub (first replace)
open Seven (rotate)
open Three (Pin)
open Ivy.Fifo (Word)
open Fir (view)
open Recurrent (frame)
open Routing.Op (LeftEq)

def Slot (x : Row) (z : Int) (y : Row) (i : Value) := Active (view x (z+1)) y i

structure Issued (x : Row) (z : Int) (y : Row) (b : Bool) : Prop where
  bit : x z=b
  command : Rule30.Packet.Has x (z-18) 19 (Opcode.key b)
  suffix : LeftEq (view x (z+1)) (batch (Opcode.key b::trail) y)

variable {x y : Row} {z : Int} {i : Value} {v : Word}

theorem Slot.issue (g : Slot x z y i) : Issued x z y (first i) := by
  refine ⟨?_,?_,Active.installed g⟩
  · have h := Active.native g
    rwa [view,show z+1+(-1)=z by omega] at h
  intro j l
  have h := Active.command g j l
  change (Opcode.key (first i)).testBit j=view x (z+1) (-↑(19:Nat)+↑j) at h
  rw [h,view]
  congr 1
  omega

theorem Slot.same (g : Slot x z y i) : replace x z (first i)=x := by
  funext j
  rw [replace,←g.issue.bit]
  split
  · rename_i h
    rw [h]
  rfl

theorem Slot.force (g : Slot x z y i) (b : Bool) :
    Held (frame (view (replace x z b) (z+1)) 6) y (dest (action i b)) := by
  have h := Active.execute g b
  have e : replace (view x (z+1)) (-1) b=view (replace x z b) (z+1) := by
    funext j
    simp only [replace,view,show z+1+j=z ↔ j= -1 by omega]
  rwa [e] at h

theorem Slot.after (g : Slot x z (link y) i) (b : Bool) :
    Slot (run (replace x z b) 1326) (z-612) y (rotate (action i b)) := by
  have h := Held.step (a:=connector) (y:=block y) (g.force b)
  rw [connector_cost,connector_act] at h
  have a := (Opcode.prepare (y:=y) h).active
  have e (w : Row) :
      Opcode.edge (frame (frame (frame (view w (z+1)) 6) 77) 18)=
        view (run w 1326) (z-612+1) := by
    have u (r : Row) : Opcode.edge r=frame r 1 := by
      funext j
      rw [Opcode.edge,view,frame]
      congr 1 <;> omega
    rw [u,←Recurrent.frame_add,←Recurrent.frame_add,←Recurrent.frame_add]
    funext j
    rw [frame,Fir.view_run,view,view]
    congr 1 <;> omega
  rwa [e] at a

theorem Slot.next (g : Slot x z (link y) i) :
    Slot (run x 1326) (z-612) y (rotate i) := by
  have h := g.after (first i)
  rwa [g.same,Opcode.action_first] at h

theorem Slot.take (g : Slot x 2951 (last v y) i) (b : Bool) :
    Seven.Branch (run (replace x 2951 b) 1311) v y (rotate (action i b)) := by
  have h := Held.step (a:=choose v) (y:=Toggle.gate (Seven.outputTape v y)) (g.force b)
  rw [cost_choose,choose_act] at h
  have e (w : Row) :
      frame (frame (view w (2951+1)) 6) 84=view (run w 1170) 2412 := by
    rw [←Recurrent.frame_add]
    funext j
    rw [frame,Fir.view_run,view,view]
    congr 1 <;> omega
  rw [e] at h
  have a := Pin.enter (o:=Seven.enable v) (i:=rotate (action i b)) (y:=Seven.outputTape v y) h
  rwa [←run_add] at a

theorem Slot.branch (g : Slot x 2951 (last v y) i) :
    Seven.Branch (run x 1311) v y (rotate i) := by
  have h := g.take (first i)
  rwa [g.same,Opcode.action_first] at h

end Rule30.HiddenTile.Holly.Home.Radix.Commands
