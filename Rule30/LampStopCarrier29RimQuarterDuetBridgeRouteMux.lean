import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteSelect

/-! Independent operands in a self-timed pair lookup.
A low flag selects index h, a high flag selects index h+d.
Neither h nor the flag is used in preparing the western tape.
A four-cell group gives two independent operands per location. -/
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

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route

open Tile

def pair (u : Cells) : Cells := fun i => if i%2=0 then u (i/2) else !u (i/2)
def leftOrRight (a : Bool) (h d : Nat) := if a then h+d else h

theorem pair_left (u : Cells) (j : Nat) : pair u (2*j)=u j := by
  rw [pair,if_pos (by omega),show 2*j/2=j by omega]

theorem pair_right (u : Cells) (j : Nat) : pair u (2*j+1)=(!u j) := by
  rw [pair,if_neg (by omega),show (2*j+1)/2=j by omega]

theorem price (u : Cells) (j : Nat) : address (pair u) (2*j)=75*j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ 2,address,address,ih,pair_left,pair_right,Nat.mul_succ]
    cases u j <;> simp <;> omega

variable {x : Row} {n h d : Nat} {a : Bool} {u : Cells}

theorem Live.pick (g : Live x n (75*h) a (install (75*d) (pair u))) :
    let j := leftOrRight a h d
    Selected (input x n (75*d)) (Tile.date (2*j)) (u j) (suffix (pair u) (2*j)) := by
  have f := g.select (j:=2*leftOrRight a h d) (by
    rw [price];cases a <;> simp [leftOrRight] <;> omega)
  rw [pair_left] at f
  exact f

theorem Live.mux (g : Live x n (75*h) a (install 75 (pair u))) :
    let j := if a then h+1 else h
    Selected (input x n 75) (Tile.date (2*j)) (if a then u (h+1) else u h)
      (suffix (pair u) (2*j)) := by
  have f := Live.pick (d:=1) g
  cases a <;> exact f

theorem Live.read {z : Memory.Table} (g : Live x n (150*h) a (install (150*d) (Memory.cells z)))
    (v : leftOrRight a h d<z.length) :
    let j := leftOrRight a h d
    let i := 4*j
    let data := z[j]
    let y := input x n (150*d)
    Selected y (Tile.date i) data.1 (suffix (Memory.cells z) i) ∧
    run y (Tile.date i+2639) (-1571)=(!data.1 && data.2) := by
  have f := g.select (j:=4*leftOrRight a h d) (by
    rw [Memory.price _ (Nat.le_of_lt v)];cases a <;> simp [leftOrRight] <;> omega)
  have q := Memory.entry z v (i:=0) (by decide)
  rw [Nat.add_zero] at q
  rw [q] at f
  have m := f.act
  rw [Tile.suffix,Nat.add_zero,Memory.entry z v (i:=1) (by decide)] at m
  exact ⟨f,m⟩

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route
end Rule30.LampStop.Carrier29.Rim
