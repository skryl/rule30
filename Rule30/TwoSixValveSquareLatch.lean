import Rule30.TwoSixValveSquareSwitch

/-!
A bounded alternative to supplying an arbitrary revised count.
Capture the unselected register's predicate before the intervention
from three adjacent cells. Use the selected physical decision on
arrival. These two bits determine the entire request word.
-/
namespace Rule30.Two.Six.Valve.Square
open Ray.Field (Board Calibrated)
open Ray (Table)
open Track (Machine Line Listen)
open Dual (offset)
open Dual.Pulse (altered zeroWire)
variable {m : Nat}

def clamp (c : Ray.State m) : Ray.State m := ⟨c.pc,(!decide (c.x=0)).toNat,(decide (0<c.y)).toNat⟩

def request (c : Ray.State m) (b : Bool) := (decide (reg c b=0)).toNat

def preview (s : Board) (v : Machine m) (z : Line) (i : Nat) :=
  Dual.Pulse.localBit (Dual.Pulse.actual s (v.port.now-1)) (z.sites i)

def latch (s : Board) (p : Table m) (v : Machine m) (z : Line) : Log.Entry m :=
  let bit := (!(zeroWire (altered s p v z 1) p v z)).toNat
  let axis := axis p v
  let x := if axis then bit else (!(preview s v z (offset v))).toNat
  let y := if axis then (preview s v z (offset v+2)).toNat else bit
  (v.pc,word (2*x) (2*y))

theorem bounded (s : Board) (p : Table m) (v : Machine m) (z : Line) :
    (latch s p v z).2.length≤5 := by
  simp only [latch,size]
  have b : ∀ x y : Bool, 2*x.toNat+2*y.toNat+1≤5 := by decide
  cases axis p v <;> exact b _ _

theorem clamped (s : Board) (i : Nat) (c : Ray.State m) (h : Pair s i c.x c.y) :
    Pair s i (clamp c).x (clamp c).y := by
  rw [Pair,h.1,h.2.1,h.2.2,clamp]
  cases c.x <;> cases c.y <;> simp

theorem opposite (c : Ray.State m) (b : Bool) : reg (clamp c) b=0 ↔ 0<request c b := by
  obtain ⟨_,x,y⟩ := c
  cases b <;> cases x <;> cases y <;> simp [reg,clamp,request]

variable {s : Board} {v q : Machine (count m)} {p : Table m} {c : Ray.State m} {z : Line}

theorem preview_eq (s : Board) (v : Machine m) (z : Line) (i : Nat) (l : 0<v.port.now) :
    preview s v z i=Track.raw s z v.port.now i := by
  unfold preview Dual.Pulse.actual
  rw [←Dual.Pulse.one,Nat.sub_add_cancel l]
  rfl

theorem latched (h : Calibrated s) (g : Switch s p v c z) :
    latch s (table p) v z=
    start (config (revised (table p) v (clamp c) (request c (axis (table p) v)))) := by
  obtain ⟨_,_,_,_,e,_⟩ := g.warning
  obtain ⟨_,f,_⟩ := g.state.entry
  have y := f.extent
  have pos : 0<v.port.now := by have := e.ready;omega
  have x := g.state.low
  have i : Track.raw s z v.port.now (offset v)=decide (c.x=0) :=
    (g.listen.raw_eq h (by omega)).trans x.1
  have j : Track.raw s z v.port.now (offset v+2)=decide (0<c.y) :=
    (g.listen.raw_eq h (by omega)).trans x.2.2
  have t : zeroWire (Dual.Pulse.actual s) (table p) v z=decide (reg c (axis (table p) v)=0) := by
    change (if axis (table p) v then Track.raw s z v.port.now (Dual.Pulse.index (table p) v)
       else !(Track.raw s z v.port.now (Dual.Pulse.index (table p) v)))=_
    unfold axis Dual.Pulse.index reg
    cases Ray.selects (table p v.pc) <;> simp [i,j]
    cases c.y <;> simp
  rw [latch]
  rw [e.reverse,t,Bool.not_not]
  simp only [preview_eq s v z _ pos,i,j,start,config,revised,setReg]
  cases axis (table p) v <;> simp [clamp,request,g.state.pc]

end Rule30.Two.Six.Valve.Square
