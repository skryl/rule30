import Rule30.LampStopCarrier29RimQuarterDuetBridgeRoutePatch

/-! One-site causality at the selector.
The optional edit acts on the first raw gate at its actual
arrival, leaving every other site alone. Either resulting marker
reaches the same instant with identical western stock. -/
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

def swapped (x : Row) (n k : Nat) (e : Bool) :=
  Tile.onward (frame x 6) n k e

def changed (x : Row) (n k : Nat) (e : Bool) :=
  frame (swapped x n k e) 573

variable {x y : Row} {n p t z k : Nat} {a b : Bool}

theorem later (q : Quiet y n p) (h : (p+t)%29=z%29) : Quiet (frame y t) n z := by
  intro i
  rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
  exact (q _).trans (clock_congr (by omega))

theorem throughGate (l : 2≤n) (f : Arrival x n 23 (6+29*k)) (s : Strip x n 2075 (sensor a))
    (w : Strip x (n+2075) 763 (code b)) (q : Quiet y (n+2075) 9)
    (h : West x (n+2075)=West y (n+2075)) (e : Bool) :
    Pair.Signal (changed x n k e) (n+2838) 0 0 (some (Logic.output (a ^^ e) b)) ∧
    West (changed x n k e) (n+2838)=West (frame y (2043+29*k)) (n+2838) := by
  have d := active l f s
  have u := (sense a).carries s (t:=6) (fun i h => f.prior i (by omega))
  have g := Pilot.compose 9 6 15 u (by decide) d.live
  rw [show 6+(1464+29*k)=1470+29*k by omega] at g
  have z : West (swapped x n k e) (n+2075)=West (frame x (1470+29*k)) (n+2075) := by
    have m := d.stock e
    rw [←Ruler.add,show 6+(1464+29*k)=1470+29*k by omega] at m
    exact m
  have c : Strip (swapped x n k e) (n+2075) 763 (Logic.plate b) := by
    rw [Strip,z]
    exact (write b).ready w g.prior (by
      rw [show (1470+29*k)%29=1470%29 by omega];exact openCode b)
  have v := Logic.gate (x:=swapped x n k e) (b:=b) (by omega) (d.flag e) c (Logic.pass b)
    (by cases b <;> decide +kernel) (by decide)
  have z' := z.trans (Tile.startTogether h (by omega) g.prior q _ (Nat.le_refl _))
  have y' : Strip y (n+2075) 763 (code b) := by rw [Strip,←h];exact w
  have d' : Quiet (frame y (1470+29*k)) (n+2838) 7 :=
    later ((write b).silent y' q) (by omega)
  have j := Tile.sameAfter (Tile.farther z' (m:=n+2838) (by omega)) (by omega)
    (p:=7) (t:=573) v.prior (fun i _ => d' i)
  rw [←Ruler.add y,show 1470+29*k+573=2043+29*k by omega] at j
  exact ⟨⟨rfl,by omega,by rw [Ruler.origin];exact v.active⟩,j⟩

theorem original (x : Row) (n k : Nat) :
    changed x n k false=frame x (2043+29*k) := by
  rw [changed,swapped,Tile.usual,←Ruler.add,←Ruler.add]
  rw [show 6+(1464+29*k+573)=2043+29*k by omega]

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route
end Rule30.LampStop.Carrier29.Rim
