import Rule30.DoubleTapePentRadixCommandsSlot

/-! The three freshly issued commands, a physical branch and three
outgoing pins on one turn. A command edit acts before the next
writer, so later commands incorporate that edit. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Commands
open Hub (first second third replace)
open Seven (rotate)
open Ivy.Fifo (Word)
open Opcode (front block action)
open Fir (view)
open Recurrent (frame)

structure Scan (x : Row) (v : Word) (y : Row) (a b c : Bool) : Prop where
  one : Issued (run x 60489) 4175 (head v y) a
  two : Issued (run x 61815) 3563 (middle v y) b
  three : Issued (run x 63141) 2951 (last v y) c

def oneEdit (x : Row) (b : Bool) := replace (run x 60489) 4175 b
def twoEdit (x : Row) (b : Bool) := replace (run x 61815) 3563 b
def threeEdit (x : Row) (b : Bool) := replace (run x 63141) 2951 b

variable {x y : Row} {i : Value} {v : Word}

theorem Round.one (g : Round x i v y) : Slot (run x 60489) 4175 (head v y) i := by
  have h := Held.step (a:=front) (y:=block (head v y)) (Station.Round.arrival g)
  change Held _ _ (apply front (entering i)) at h
  rw [Opcode.front_cost,Opcode.front_act] at h
  have s := (Opcode.prepare (y:=head v y) h).active
  have e : Opcode.edge (frame (frame (view (run x 59241) 4752) 77) 18)=
      view (run x 60489) 4176 := by
    have u (r : Row) : Opcode.edge r=frame r 1 := by
      funext j
      rw [Opcode.edge,view,frame]
      congr 1 <;> omega
    rw [u,←Recurrent.frame_add,←Recurrent.frame_add]
    funext j
    rw [frame,Fir.view_run,←run_add,view,view]
    congr 1 <;> omega
  rwa [e] at s

theorem Round.two (g : Round x i v y) : Slot (run x 61815) 3563 (middle v y) (rotate i) := by
  have h := Slot.next (y:=middle v y) g.one
  rwa [←run_add] at h

theorem Round.three (g : Round x i v y) :
    Slot (run x 63141) 2951 (last v y) (rotate (rotate i)) := by
  have h := Slot.next (y:=last v y) g.two
  rwa [←run_add] at h

theorem Round.scan (g : Round x i v y) : Scan x v y (first i) (second i) (third i) := by
  rw [←(Seven.rotated i).1,←(Seven.rotated i).2.1]
  exact ⟨g.one.issue,g.two.issue,g.three.issue⟩

theorem Round.branch (g : Round x i v y) : Seven.Branch (run x 64452) v y i := by
  have h := g.three.branch
  rwa [(Seven.rotated i).2.2,←run_add] at h

theorem Round.output (g : Round x i v y) :
    Seven.Trio (run x 65778) 1742 (Seven.close y) (Seven.update v i) := by
  have h := g.branch.output
  rwa [←run_add] at h

theorem Round.editOne (g : Round x i v y) (b : Bool) :
    Seven.Branch (run (oneEdit x b) 3963) v y (action i b) := by
  have h := Slot.after (y:=middle v y) g.one b
  have a := (Slot.next (y:=last v y) h).branch
  rwa [(Seven.rotated _).2.2,←run_add,←run_add] at a

theorem Round.editTwo (g : Round x i v y) (b : Bool) :
    Seven.Branch (run (twoEdit x b) 2637) v y (rotate (rotate (action (rotate i) b))) := by
  have h := (Slot.after (y:=last v y) g.two b).branch
  rwa [←run_add] at h

theorem Round.editThree (g : Round x i v y) (b : Bool) :
    Seven.Branch (run (threeEdit x b) 1311) v y (rotate (action (rotate (rotate i)) b)) :=
  g.three.take b

end Rule30.HiddenTile.Holly.Home.Radix.Commands
