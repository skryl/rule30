import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomQuadCross

/-!
Turn both surviving data bits back into a canonical panel.
The continuation is arbitrary. Twenty ticks suffice after the
arithmetic instruction and no fresh copy of the bits is loaded.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad.Cross
open Commands (Op)
open Carrier (ray)
open Packet (Has)
open Plan.Packed (join)
set_option maxRecDepth 8200
set_option maxHeartbeats 3200000

def front := Register.pulses "0200220010012"
def back := Register.pulses "0310300"
def release (p : Stream) := cat front (lower 4 (cat back p))
def turn (p : Stream) := stream (release p)
def rotate (r : Reg) : Reg := ⟨!r.hi,r.lo⟩

def near (r : Reg) := front.foldl extend (after r)
def far (r : Reg) : Span := ((near r).1-8,(near r).2 >>> 8)
def result (r : Reg) := back.foldl extend (far r)

theorem offered (p : Stream) : stem 4 (cat back p)=0x21 := by
  have e : Same 0 p (fun _=>zero) := fun _ h=>by omega
  have f : Same 4 (cat back p) (cat back (fun _=>zero)) := by
    intro i h
    exact e.cat back i (by change i<7+0;omega)
  rw [sameStem f];decide +kernel

theorem returns (r : Reg) :
    8≤(near r).1 ∧ Packet.agree 8 (near r).2 0x21 ∧
    16≤(result r).1 ∧ unpack (result r).2=packed (rotate r) := by
  obtain ⟨l,h⟩ := r
  cases l <;> cases h <;> decide +kernel

variable {x : Row} {t : Nat} {j : Int} {p : Stream} {r : Reg}

theorem close (h : Sends x t j (release p)) (z : Known x t j (after r)) :
    Slot x (t+20) (j+8) p (rotate r) := by
  obtain ⟨a,b⟩ := Sends.take h
  have v : Known x (t+13) j (near r) := z.sweep a
  obtain ⟨l,u,d,g⟩ := returns r
  have k : Has (ray x (t+13)) (j+1) (2*4) (stem 4 (cat back p)) := by
    rw [offered]
    exact Packet.Has.replace v l u
  have w : Sends x (t+13) (j+8) (cat back p) := rise b k
  have f : Known x (t+13) (j+8) (far r) := by
    apply behind (n:=8) v (by omega)
    simp [Packet.agree]
  obtain ⟨m,n⟩ := w.take
  exact ⟨n,((f.sweep m).panel d).trans g⟩

theorem cycle (g : Slot x t j (turn p) r) :
    Slot x (t+64) (j+34) p (rotate r) := by
  obtain ⟨_,_,d,h,_⟩ := transfer g
  rw [show t+64=t+44+20 by omega,show j+34=j+26+8 by omega]
  exact close d.input h

theorem channels (g : Slot x t j (turn p) r) :
    ray x (t+29) (j+28)=r.hi ∧
    ray x (t+38) (j+30)=(!r.hi) ∧
    ray x (t+44) (j+34)=(!r.hi) ∧ ray x (t+44) (j+39)=r.lo ∧
    ray x (t+64) (j+42)=(!r.hi) ∧ ray x (t+64) (j+50)=r.lo := by
  obtain ⟨h,a,d,_,u⟩ := transfer g
  obtain ⟨l,f⟩ := (cycle g).raw
  rw [show j+28=j+20+8 by omega,show j+34=j+26+8 by omega,
    show j+42=j+34+8 by omega,show j+50=j+34+16 by omega]
  exact ⟨h.read,a,d.read,u,l,f⟩

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad.Cross
