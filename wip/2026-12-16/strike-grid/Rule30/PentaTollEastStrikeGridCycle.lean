import Rule30.PentaTollEastStrikeGridWire
import Rule30.PentaTollEastStrikeGridRoute

namespace Rule30.Penta.Toll.East.StrikeGrid
open HiddenTile
open ForwardLoom.B75
open Rule30.Packet (Has agree evolve)
open Routing.Op (LeftEq)
open Plan.Packed (join)
open HiddenTile.Fir (view)
set_option Elab.async false
set_option maxHeartbeats 20000000
set_option maxRecDepth 650
open HiddenTile.Holly.Home (batchSame loadSame)
open Meter (spins spinCost spinApply)
open Routing.Op (Pins)
open StrikePort (Digit Register)

/-! One stationary cycle. Its two active windows are separated
by 113211 ticks. The template repeats after 524288 ticks. -/

open StrikePort (source picked)
open Two.Feedback.Five (Held packet)

variable {x y : Row}

theorem cycle (h : Held x (load y) 1) :
    Zone (run x 69537) (source x) ∧ Held (run x 524288) y 1 := by
  have v := Duet.round (y:=path (finish y)) (Quartet.erased 1) h
  rw [Duet.sensor,(StrikePort.convert _ _).1] at v
  obtain ⟨a,b⟩ := route (i:=picked x) (y:=finish y) v
  have f := returns b
  rw [picked,(StrikePort.convert _ _).2] at a
  rw [←run_add,←run_add] at f
  exact ⟨a,f⟩

def build : Nat → Row
  | 0 => fun _ => false
  | n+1 => load (build n)
def supply : Row := fun j => if j<0 then build ((-j).toNat/524288+1) j else false
def row (u : List Bool) : Row := fun j =>
  if j<0 then supply j else if j<8 then (packet 1).testBit j.toNat
  else u[(j-8).toNat]?.getD false

theorem stable (u v k : Nat) (a : k≤u) (b : k≤v) :
    Pins (build u) (524288*k) (build v) := by
  induction k generalizing u v with
  | zero => intro i g h;simp at g;omega
  | succ k ih =>
    cases u with
    | zero => omega
    | succ u =>
      cases v with
      | zero => omega
      | succ v =>
        rw [build,build,show 524288*(k+1)=524288+524288*k by omega]
        exact loadPins (ih u v (by omega) (by omega))

theorem stock (k : Nat) : Pins supply (524288*k) (build k) := by
  intro j l u
  rw [supply,if_pos u]
  exact stable ((-j).toNat/524288+1) k (min ((-j).toNat/524288+1) k) (Nat.min_le_left _ _)
    (Nat.min_le_right _ _) j (by omega) u

theorem assembled : LeftEq supply (load supply) := by
  intro j u
  rw [supply,if_pos u,build]
  exact (loadPins (stock ((-j).toNat/524288)) j (by omega) u).symm

theorem seed (u : List Bool) : Held (row u) supply 1 := by
  constructor
  · intro j l;rw [row,if_pos l]
  intro j l
  simp only [row,Int.zero_add,if_neg (by omega : ¬(j:Int)<0),if_pos (by omega : (j:Int)<8),
    Int.toNat_ofNat]

theorem runs (h : Held x supply 1) (k : Nat) :
    Held (run x (524288*k)) supply 1 := by
  induction k with
  | zero => exact h
  | succ k ih =>
    rw [Nat.mul_succ,run_add]
    exact (cycle (y:=supply) ⟨ih.base.trans assembled,ih.data⟩).2

theorem every (h : Held x supply 1) (k : Nat) :
    Zone (run x (524288*k+69537)) (run x (524288*k+69108) 168) := by
  have y := runs h k
  rw [run_add,run_add]
  exact (cycle (y:=supply) ⟨y.base.trans assembled,y.data⟩).1

end Rule30.Penta.Toll.East.StrikeGrid
