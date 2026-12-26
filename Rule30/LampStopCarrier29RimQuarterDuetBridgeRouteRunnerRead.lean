import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerRoad

/-! The accumulated charges of successively overwritten
headers choose a live two-bit command. Every record occupies the
same number of rays, and contributes a fixed speed correction
plus one address unit when the rewritten header is high. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner

open Rearm (West)
open Tile.Memory (Table)

/-- 33 writes, 173 charges on the fresh state, 23 on its complement.
The extra 30 inversions restore both exterior phases. -/
def record : Form where
  ops b := [.write b] ++ List.replicate 173 .charge ++ [.write true] ++
    List.replicate 23 .charge ++ List.replicate 31 (.write true)
  width := 119455
  base := 87000
  delta := 4350
  pos := by decide
  shape := by decide +kernel
  phase := by decide +kernel
  output := by decide +kernel
  time := by decide +kernel

def stream (u : List Bool) : RingScan.Tape := fun i => u[i]?.getD true

/-- The terminal write is charged as well. Choosing false for b
forces its output low, leaving earlier charges as the only choice. -/
def last (u : List Bool) (a b : Bool) :=
  Logic.output (bit (stream u) a u.length) b

def arm (w u : List Bool) (a b : Bool) :=
  2*w.count true + total (stream u) a u.length + (last u a b).toNat

def pad (w u : List Bool) := 46*w.length+20*u.length
def store (z : Table) (w u : List Bool) :=
  List.replicate (pad w u) (true,true) ++ z
def index (w u : List Bool) (a b : Bool) := 4*(pad w u+arm w u a b)
def time (w u : List Bool) (a b : Bool) := 55245+Tile.date (index w u a b)

def raw (z : Table) (w u : List Bool) (a b : Bool) :=
  seed a (Table.slots w) (record.lane (stream u) u.length
    (Rec.concat (code b).testBit 763 (supply 150 (Tile.Memory.cells (store z w u)))))

def board (z : Table) (w u : List Bool) (a b : Bool) :=
  station (Sensor.translate (raw z w u a b) (-↑(119455*u.length:Nat))) 150

variable {z : Table} {w u : List Bool} {a b : Bool}

theorem bound (h : 2*w.length+u.length+2≤z.length) : arm w u a b<z.length := by
  have e : w.count true≤w.length := List.count_le_length
  have f := budget (stream u) a u.length
  unfold arm
  cases last u a b <;> simp <;> omega

theorem room (h : arm w u a b<z.length) :
    pad w u+arm w u a b<(store z w u).length := by
  simp only [store,List.length_append,List.length_replicate]
  omega

theorem price (h : arm w u a b<z.length) :
    3416*(2*w.length)+(Table.slots w).count true+
    3000*u.length+150*total (stream u) a u.length+150*(last u a b).toNat=
      Tile.address (Tile.Memory.cells (store z w u)) (index w u a b) := by
  rw [Table.weight,index,Tile.Memory.price _ (Nat.le_of_lt (room h))]
  unfold arm pad
  omega

theorem read (h : arm w u a b<z.length) :
    Tile.Memory.cells (store z w u) (index w u a b)=z[arm w u a b].1 ∧
    Tile.Memory.cells (store z w u) (index w u a b+1)=z[arm w u a b].2 := by
  have f {i : Nat} := Tile.Memory.entry (i:=i) _ (room h)
  have q := f (i:=0) (by decide)
  have s := f (i:=1) (by decide)
  have g : (store z w u)[pad w u+arm w u a b]'(room h)=z[arm w u a b] := by
    simp [store,List.getElem_append_right,Nat.add_sub_cancel_left]
  rw [Nat.add_zero,g] at q
  rw [g] at s
  exact ⟨q,s⟩

theorem path (z : Table) (w u : List Bool) (a b : Bool) (j : Nat) (d : j≤u.length) :
    Pair.Signal (raw z w u a b) (2077+119455*j) 9
      (1470+29*(3416*(2*w.length)+(Table.slots w).count true+3000*j+
        150*total (stream u) a j)) (some (bit (stream u) a j)) := by
  unfold raw
  obtain ⟨r,e⟩ := Form.initial (seedWest _ _ _).2 d (g:=record) (v:=stream u)
    (s:=Rec.concat (code b).testBit 763 (supply 150 (Tile.Memory.cells (store z w u))))
  have p := runLane (by decide) (start a _ (Table.length w)) e
  have c : record.delay (stream u) a j=87000*j+4350*total (stream u) a j := rfl
  rw [c,show 1470+29*(3416*(2*w.length)+(Table.slots w).count true)+
    (87000*j+4350*total (stream u) a j)=1470+29*(3416*(2*w.length)+
      (Table.slots w).count true+3000*j+150*total (stream u) a j) by omega] at p
  exact p

theorem road (z : Table) (w u : List Bool) (a b : Bool) :
    West (raw z w u a b) (2077+119455*u.length)=
      Rec.concat (code b).testBit 763 (supply 150 (Tile.Memory.cells (store z w u))) :=
  Form.remainder (g:=record) (v:=stream u) (seedWest _ _ _).2

theorem answer (h : arm w u a b<z.length) :
    Selected (board z w u a b) (time w u a b) z[arm w u a b].1
      (Tile.suffix (Tile.Memory.cells (store z w u)) (index w u a b)) := by
  have p := launch (path z w u a b _ (Nat.le_refl _)) b (road _ _ _ _ _)
    (by decide) (price h)
  rw [show boot 150=55245 by decide,(read h).1] at p
  exact p

theorem answerAt (h : arm w u a b<z.length) (c : Bool) (t : Nat) :
    Tile.Response (board z w u a b) t c ↔ t=time w u a b ∧ c=z[arm w u a b].1 := by
  refine ⟨fun q => q.unique (answer h).first,?_⟩
  rintro ⟨rfl,rfl⟩
  exact (answer h).first

theorem execute (h : arm w u a b<z.length) :
    let x := board z w u a b
    let d := z[arm w u a b]
    let t := time w u a b
    Tile.Response x t d.1 ∧ run x (t+445) (-606)=(!d.1) ∧
    run x (t+2639) (-1571)=(!d.1 && d.2) := by
  have y := answer h
  have f := y.act
  rw [Tile.suffix,Nat.add_zero,(read h).2] at f
  exact ⟨y.first,y.contact,f⟩

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
