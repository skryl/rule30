import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestAdderLoopLoomQuadReach

/-!
A generated arithmetic flag can reenter the two-bit controller.
The low output is always the flag. The high output may be the
flag, its negation or either constant. All fourteen sites beyond
the carrier are free at entry.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
open Carrier (ray)
open Commands (Op)
set_option maxRecDepth 8200
set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2700000

def relay (f : Map) := Register.pulses (match f.1,f.2 with
  | false,false => "3330030232300313032030"
  | true,false  => "333033000200310310300"
  | false,true  => "333003000200310332030"
  | true,true   => "3330030232302310332030")
def start (h : Bool) : Span := (2,2*h.toNat)
def receive (f : Map) (p : Stream) := lane (relay f) p
def restore (f : Map) (h : Bool) : Reg := ⟨h,atBit f h⟩
def cost (f : Map) : Nat := if f.1=f.2 then 22 else 21

theorem reception (f : Map) (h : Bool) :
    let s := (relay f).foldl extend (start h)
    (relay f).length=cost f ∧ 16≤s.1 ∧ unpack s.2=packed (restore f h) := by
  obtain ⟨a,b⟩ := f
  revert a b h
  decide +kernel

variable {x : Row} {t : Nat} {j : Int} {p : Stream} {h : Bool} {f : Map}

theorem fromCarrier (g : Held x t j (receive f p) h) :
    Slot x (t+cost f) (j+6) p (restore f h) := by
  have a : Starts (relay f) := by
    intro q
    obtain ⟨l,u⟩ := f
    cases l <;> cases u <;> exact ⟨rfl,rfl,rfl⟩
  obtain ⟨e,k⟩ := openLane (l:=h) (p:=p) a g.input g.data
  have b : Known x t (j+6) (start h) := by
    intro i w
    change i<2 at w
    rcases (show i=0 ∨ i=1 by omega) with rfl|rfl
    · rw [show j+6+1+↑(0:Nat)=j+4+3 by omega]
      have z := congrArg (fun q:State=>q.2.2.2.1) g.data
      change _ = ray x t (j+4+3)
      rw [show ray x t (j+4+3)=false from z]
      cases h <;> rfl
    · rw [show j+6+1+↑(1:Nat)=j+8 by omega,g.read]
      cases h <;> rfl
  obtain ⟨l,u,v⟩ := reception f h
  rw [←l]
  exact ⟨k,((b.sweep e).panel u).trans v⟩

theorem duplicate (g : Held x t j (receive (false,true) p) h) :
    Slot x (t+21) (j+6) p ⟨h,h⟩ := by
  have z := fromCarrier g
  rw [show restore (false,true) h=⟨h,h⟩ by cases h <;> rfl] at z
  exact z

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West.Adder.Joint.Loop.Loom.Quad
