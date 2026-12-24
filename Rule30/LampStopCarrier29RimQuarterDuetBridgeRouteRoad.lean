import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteStart
import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteClock

/-! A straight sequence of 481-ray conditional charges,
a 199-ray release and at most 28 passive pads. The pads restore
the staggered phase of the downstream table without any inverse
evolution or knowledge of the arriving count. -/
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

open Rearm (West)
open Tile (Cells Fresh)

def path (r : Nat) := List.replicate r Pair.Op.use ++ [.release]
def space (r : Nat) := List.replicate (compensate r) false

theorem restore (r : Nat) :
    (17+4*r+5*compensate r)%29=23 ∧ boot r%29=0 ∧ compensate r<29 := by
  unfold boot compensate
  omega

def translate (x : Row) (n r : Nat) :=
  Sensor.translate (frame x (boot r)) (-↑(n+width r-2:Nat))

structure Road (x : Row) (n r : Nat) (v : Cells) : Prop where
  use : Pair.Stack x (n+2838) 16 (path r)
  rest : Packed x (n+3037+481*r) (17+4*r) (space r)
  stock : Fresh x (n+width r) v

variable {x : Row} {v : Cells} {n r k i : Nat} {a : Bool}

theorem passAt (path' : Pair.Stack x (n+2838) 16 (path r))
    (rest' : Packed x (n+3037+481*r) (17+4*r) (space r))
    (f : Pair.Signal x (n+2838) 16 (2043+29*k) (some a)) :
    Arrival x (n+width r) 23 (boot r+(6+29*(k+r*a.toNat))) := by
  obtain ⟨q,y,_⟩ := Pair.loop r f (by omega) (v:=[.release]) path'
  have m := Pair.release q (by omega) y
  rw [show n+2838+481*r+199=n+3037+481*r by omega,
    show 16+4*r+1=17+4*r by omega] at m
  have h := (m.through (u:=space r) (v:=[]) (by omega) (by rw [List.append_nil];exact rest')).1
  simp only [space,List.length_replicate,Carrier29.cost,List.count_replicate,
    Bool.false_eq_true,show (false==true)=false by decide,if_false,Nat.mul_zero,Nat.add_zero] at h
  rw [show n+3037+481*r+715*compensate r=n+width r by unfold width;omega,
    show 2043+29*k+344*r+29*(r*a.toNat)+144+488*compensate r=
    boot r+(6+29*(k+r*a.toNat)) by unfold boot;omega] at h
  have z := (restore r).1
  have u := (restore r).2.1
  refine ⟨by omega,?_,h.active⟩
  intro i l
  exact (h.prior i l).trans (clock_congr (by omega))

theorem Road.pass (g : Road x n r v)
    (f : Pair.Signal x (n+2838) 16 (2043+29*k) (some a)) :
    Arrival x (n+width r) 23 (boot r+(6+29*(k+r*a.toNat))) :=
  passAt g.use g.rest f

theorem Road.initial (g : Road x n r v) (h : Before x (n+width r) 23 (boot r)) :
    Fresh (translate x n r) 2 v := by
  have w (j : Nat) : Before x (n+width r+3741*j) 23 (boot r) := by
    induction j with
    | zero => simpa
    | succ j ih =>
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact (Tile.initial _).carries (g.stock j) ih
  intro j i l
  have c : Strip (frame x (boot r)) (n+width r+3741*j) 3741 (Tile.dawn (v j)) :=
    (Tile.initial _).ready (g.stock j) (w j) (by
      rw [(restore r).2.1]
      cases v j <;> decide +kernel)
  change translate x n r (-↑(2+3741*j+i:Nat))=_
  rw [translate,Sensor.translate,
    show (-↑(2+3741*j+i:Nat):Int)+(-↑(n+width r-2:Nat))=
      -↑(n+width r+3741*j+i:Nat) by unfold width;omega]
  exact c _ l

theorem Road.enter (g : Road x n r v)
    (f : Pair.Signal x (n+2838) 16 (2043+29*k) (some a)) :
    Fresh (translate x n r) 2 v ∧
    Arrival (translate x n r) 2 23 (6+29*(k+r*a.toNat)) := by
  have w := g.pass f
  refine ⟨g.initial (fun i l => w.prior i (by omega)),?_⟩
  have z : Arrival (frame x (boot r)) (n+width r) 23 (6+29*(k+r*a.toNat)) := by
    refine ⟨by omega,?_,by rw [←Ruler.add];exact w.active⟩
    intro i l
    rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
    have e := (restore r).2.1
    exact (w.prior _ (by omega)).trans (clock_congr (by omega))
  rw [show n+width r=2+(n+width r-2) by unfold width;omega] at z
  exact Wall.initial z

theorem Road.select (g : Road x n r v)
    (f : Pair.Signal x (n+2838) 16 (2043+29*k) (some a))
    (e : k+r*a.toNat=Tile.address v i) :
    Selected (translate x n r) (Tile.date i) (v i) (Tile.suffix v i) := by
  obtain ⟨c,y⟩ := g.enter f
  rw [e] at y
  exact choose c y

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route
end Rule30.LampStop.Carrier29.Rim
