import Rule30.DoubleTapePentRadixPairPin

/-! The three old commands operate on the actual packet. The data
pulses that arrive later interact with that packet in two stages.
Both stages return to one common stationary interface. -/
namespace Rule30.HiddenTile.Holly.Home.Radix.Pair
open Hub (first second third replace)
open Seven (rotate)
open Opcode (front block)
open Commands (Slot Issued link)
open Fir (view)
open Recurrent (frame)

structure Scan (x : Row) (d : Data) (y : Row) (a b c : Bool) : Prop where
  one : Issued (run x 60489) 4175 (link (link (firstTape d y))) a
  two : Issued (run x 61815) 3563 (link (firstTape d y)) b
  three : Issued (run x 63141) 2951 (firstTape d y) c

variable {x y : Row} {i : Value} {d : Data}

theorem Round.one (g : Round x i d y) : Slot (run x 60489) 4175 (link (link (firstTape d y))) i := by
  have h := Held.step (a:=front) (y:=block (link (link (firstTape d y)))) (Station.Round.arrival g)
  change Held _ _ (apply front (entering i)) at h
  rw [Opcode.front_cost,Opcode.front_act] at h
  have s := (Opcode.prepare (y:=link (link (firstTape d y))) h).active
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

theorem Round.two (g : Round x i d y) : Slot (run x 61815) 3563 (link (firstTape d y)) (rotate i) := by
  have h := Slot.next (y:=link (firstTape d y)) g.one
  rwa [←run_add] at h

theorem Round.three (g : Round x i d y) :
    Slot (run x 63141) 2951 (firstTape d y) (rotate (rotate i)) := by
  have h := Slot.next (y:=firstTape d y) g.two
  rwa [←run_add] at h

theorem Round.scan (g : Round x i d y) : Scan x d y (first i) (second i) (third i) := by
  rw [←(Seven.rotated i).1,←(Seven.rotated i).2.1]
  exact ⟨g.one.issue,g.two.issue,g.three.issue⟩

theorem Round.inA (g : Round x i d y) : InA (run x 64493) i d.1 d.2 y := by
  have h := Opcode.Active.returns g.three
  have a := Held.step (a:=beforeA)
    (y:=Tally.gate d.1 (Seven.stage afterA (secondTape d.2 y))) h
  rw [lengths.1,Pair.inA] at a
  have q := Tally.emit (v:=d.1) (i:=pickA i)
    (y:=Seven.stage afterA (secondTape d.2 y)) a
  have e :
      frame (frame (frame (view (run x 63141) (2951+1)) 6) 80) 18=
        view (run x 64493) (2323+5) := by
    rw [←Recurrent.frame_add,←Recurrent.frame_add]
    funext j
    rw [frame,Fir.view_run,←run_add,view,view]
    congr 1 <;> omega
  rwa [e] at q

theorem Round.outA (g : Round x i d y) : OutA (run x 65778) i d.1 d.2 y := by
  have h := g.inA.emit
  rwa [←run_add] at h

theorem Round.inB (g : Round x i d y) : InB (run x 67145) i (left i d.1) d.2 y := by
  have h := g.outA.next
  rwa [←run_add] at h

theorem Round.outB (g : Round x i d y) : OutB (run x 68430) i (left i d.1) d.2 y := by
  have h := g.inB.emit
  rwa [←run_add] at h

theorem Round.contacts (g : Round x i d y) :
    run x 64493 2323=d.1 ∧ run x 65778 1742=left i d.1 ∧
    run x 67145 1099=d.2 ∧ run x 68430 518=right i d.2 :=
  ⟨g.inA.bit,g.outA.bit,g.inB.bit,g.outB.bit⟩

def outputA (x : Row) (u : Bool) := run (replace (run x 64493) 2323 u) 1285
def inputB (x : Row) (u a : Bool) := run (replace (outputA x u) 1742 a) 1367
def outputB (x : Row) (u a v : Bool) := run (replace (inputB x u a) 1099 v) 1285
def written (x : Row) (u a v b : Bool) := run (replace (outputB x u a v) 518 b) 1107

theorem Round.changed (g : Round x i d y) (u a v b : Bool) :
    outputA x u 1742=left i u ∧ inputB x u a 1099=d.2 ∧
    outputB x u a v 518=right i v ∧ Packet (written x u a v b) y (store i a b) := by
  have h := (g.inA.set u).emit
  have k := (h.send a).set v
  exact ⟨h.bit,(h.send a).bit,k.emit.bit,k.emit.send b⟩

end Rule30.HiddenTile.Holly.Home.Radix.Pair
