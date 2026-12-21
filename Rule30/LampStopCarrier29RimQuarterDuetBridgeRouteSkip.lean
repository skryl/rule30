import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteMarker

/-! Transferring an arbitrary number of earlier cells.
Every skipped cell is actually traversed. Resetting the time and
space origins removes its common displacement and leaves the
remaining lag in a fresh copy of the interface. -/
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

open Tile (Fresh Cells)

def remaining (v : Cells) (j : Nat) : Cells := fun i => v (j+i)
def focus (x : Row) (n : Nat) (v : Cells) (j : Nat) :=
  Sensor.translate (frame x (29*Tile.lag v j)) (-↑(n+3741*j-2:Nat))

variable {x : Row} {n k i j : Nat} {v : Cells}

theorem priceAfter (v : Cells) (j i : Nat) :
    Tile.address v j+Tile.address (remaining v j) i=Tile.address v (j+i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Tile.address,←Nat.add_assoc,ih,←Nat.add_assoc]
    rfl

theorem crossed (g : Fresh x n v) (l : 2≤n) (f : Arrival x n 23 (6+29*k)) (j : Nat) :
    Arrival x (n+3741*j) 23 (29*Tile.lag v j+(6+29*k)) := by
  have u (i : Nat) : Before x (n+3741*i) 23 6 := by
    induction i with
    | zero =>
      rw [Nat.mul_zero,Nat.add_zero]
      exact fun i h => f.prior i (by omega)
    | succ i ih =>
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact (Tile.initial _).carries (g i) ih
  have d := (g.boot (fun _ h => f.prior _ (by omega))).move l (Rearm.ready f) j
  rw [show 29*Tile.lag v j+(6+29*k)=6+29*(k+Tile.lag v j) by omega]
  refine ⟨by omega,?_,by rw [Ruler.add];exact d.active⟩
  intro r e
  by_cases h : r<6
  · exact u _ _ h
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 6≤r)
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.add]
  exact (d.prior p (by omega)).trans (clock_congr (by omega))

theorem leave (g : Fresh x n v) (l : 2≤n) (f : Arrival x n 23 (6+29*k)) (j : Nat) :
    Fresh (focus x n v j) 2 (remaining v j) ∧ Arrival (focus x n v j) 2 23 (6+29*k) := by
  have u := crossed g l f j
  have y : Arrival (frame x (29*Tile.lag v j)) (n+3741*j) 23 (6+29*k) := by
    refine ⟨by omega,?_,by rw [←Ruler.add];exact u.active⟩
    intro i h
    rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
    exact (u.prior _ (by omega)).trans (clock_congr (by omega))
  rw [show n+3741*j=2+(n+3741*j-2) by omega] at y
  refine ⟨?_,Wall.initial y⟩
  have full : Fresh x (n+3741*j) (remaining v j) := by
    intro i
    rw [show n+3741*j+3741*i=n+3741*(j+i) by omega]
    exact g _
  have z := phaseStock full (t:=29*Tile.lag v j) (fun _ h => u.prior _ (by omega)) (by omega)
  intro i m h
  change focus x n v j (-↑(2+3741*i+m:Nat))=_
  rw [focus,Sensor.translate,
    show (-↑(2+3741*i+m:Nat):Int)+(-↑(n+3741*j-2:Nat))=
      -↑(n+3741*j+3741*i+m:Nat) by omega]
  exact z _ _ h

theorem selectAfter (g : Fresh x n v) (l : 2≤n) (f : Arrival x n 23 (6+29*k))
    (e : Tile.address v j+k=Tile.address v (j+i)) :
    Selected (focus x n v j) (Tile.date i) (v (j+i)) (Tile.suffix v (j+i)) := by
  obtain ⟨h,d⟩ := leave g l f j
  rw [Nat.add_left_cancel (e.trans (priceAfter v j i).symm)] at d
  have q : Tile.suffix (remaining v j) i=Tile.suffix v (j+i) := by
    funext m
    rw [Tile.suffix,remaining,Tile.suffix,show j+(i+1+m)=j+i+1+m by omega]
  rw [←q]
  exact choose h d

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route
end Rule30.LampStop.Carrier29.Rim
