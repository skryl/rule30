import Rule30.CyclicScanTwinCycle
import Rule30.CyclicScanTempoVerdict
import Rule30.CyclicScanTripTable

/-! One 22-cell command releases three different signatures in 16 ticks.
The western boundary trace agrees for all three live packets, although the
command does not need to shield arbitrary unrecognized eight-cell words. -/
namespace Rule30.CyclicScan.Trip
open ForwardLoom.Braid HiddenTile
open Two.Feedback Two.Feedback.Control
open Twin (Bits Update)
open Routing.Op (LeftEq)
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet (Has)
open Plan.Packed (pack pack_lt pack_bit join)
set_option Elab.async false

def tag (z : Bits) : Five.State := if z.1 then 2 else if z.2 then 0 else 4
def width (z : Bits) := if z.1 then 8 else if z.2 then 9 else 10
def word (z : Bits) := if z.1 then 24 else if z.2 then 163 else 574
def path (z : Bits) := Stride.parse (if !z.1 && z.2 then "333313" else "333331")
def gate (z : Bits) := join 1 22 3645530 (Five.packet (tag z))
def drive (t : Nat) := Packet.evolve 3645530 t%4
def base := 0x124b51
def west (b : Int) := lay b 1 base
def prep (b : Int) : Row := fun i =>
  if i< -22 then Restart.under drive (b+22) 16 (west b) (b+28+i)
  else (3645530:Nat).testBit (i+22).toNat

abbrev Entry (x : Row) (b : Int) (z : Bits) :=
  Five.Held (view x (b+28)) (prep b) (tag z)

structure Face (x : Row) (b : Int) (z : Bits) : Prop where
  below : ∀i<b+22,x i=west b i
  above : Has x (b+22) (width z) (word z)

variable {x : Row} {b : Int} {z : Bits}

theorem pinTest : ∀u v : Bool,
    Stride.elapsed (path (u,v))=16 ∧
    Stride.checkSteps (word (u,v)) (width (u,v)) 30 (gate (u,v)) (path (u,v))=true := by
  decide +kernel

set_option maxHeartbeats 1800000 in
theorem lowTest : ∀u v : Bool,∀j : Fin 4,∀t : Fin 16,
    Packet.agree 2 (Packet.evolve (join 1 30 (gate (u,v)) j.val) t.val) (drive t.val)=true := by
  decide +kernel

theorem Entry.push (h : Entry x b z) : Has x (b+6) 30 (gate z) := by
  have p : Has x (b+6) 22 3645530 := by
    intro i l
    have g := h.base (-22+↑i) (by omega)
    rw [view,prep,if_neg (by omega),show (-22+↑i+22:Int).toNat=i by omega,
      show b+28+(-22+↑i)=b+6+↑i by omega] at g
    exact g.symm
  have q : Has x (b+6+↑(22:Nat)) 8 (Five.packet (tag z)) := by
    intro i l
    rw [show b+6+↑(22:Nat)+↑i=b+28+(0+↑i) by omega]
    exact h.data i l
  exact p.append q

theorem Entry.upper (h : Entry x b z) :
    Has (run x 16) (b+22) (width z) (word z) := by
  obtain ⟨l,c⟩ := pinTest z.1 z.2
  have u := Stride.sound h.push c
  rw [l,show b+6+↑(16:Nat)=b+22 by omega] at u
  exact u

theorem Entry.pairs (h : Entry x b z) (t : Nat) (l : t<16) :
    Strip (Ruler.frame x t) (b+6) 2 (drive t) := by
  let j : Fin 4 := ⟨pack (fun i => x (b+6+↑(30:Nat)+↑i)) 2,pack_lt _ _⟩
  have g : Has x (b+6+↑(30:Nat)) 2 j.val := by
    intro i hi
    simp [j,pack_bit,hi]
  have u := ((h.push.append g).after (m:=2) t (by omega)).replace (by exact Nat.le_refl 2)
    (lowTest z.1 z.2 j ⟨t,l⟩)
  intro i hi
  rw [Ruler.frame,show b+6+↑i+↑t=b+6+↑t+↑i by omega]
  exact (u _ hi).symm

theorem Entry.fire (h : Entry x b z) : Face (run x 16) b z := by
  refine ⟨?_,h.upper⟩
  apply Restart.realized (j:=b+22) (t:=0) (d:=16) (c:=drive)
  · intro i l
    have g := h.base (i-(b+28)) (by omega)
    rw [view,prep,if_pos (by omega),show b+28+(i-(b+28))=i by omega] at g
    exact g
  intro t l
  rw [Nat.zero_add,show b+22-↑(16:Nat)-↑(0:Nat)=b+6 by omega]
  exact h.pairs t l

end Rule30.CyclicScan.Trip
