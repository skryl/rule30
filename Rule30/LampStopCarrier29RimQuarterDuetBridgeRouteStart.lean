import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteMux

/-! A raw selector. The first 2075 rays reproduce the
two pads and the gate of a data tile. A fresh command plate
combines that raw answer with a second bit before any conditional
delay. The two possible markers always reach the same cut at the
same time. -/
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

def sensor (a : Bool) := Tile.dawn a % 2^2075
def code (b : Bool) := phaseAt (Logic.plate b) 0 9 % 2^763

theorem sense (a : Bool) : Pass (sensor a) 2075 23 9 := by
  cases a <;> constructor <;> decide +kernel

theorem write (b : Bool) : Pass (code b) 763 9 16 := by
  cases b <;> constructor <;> decide +kernel

theorem openCode (b : Bool) : phaseAt (code b) 9 (1470%29)%2^763=Logic.plate b := by
  cases b <;> decide +kernel

theorem layout (a : Bool) :
    let w := phaseAt (sensor a) 23 6
    w%2^715=Carrier29.word false 0 ∧ (w >>> 715)%2^715=Carrier29.word false 5 ∧
    (w >>> 1430)%2^645=Tile.start a := by
  cases a <;> decide +kernel

variable {x : Row} {n k : Nat} {a b : Bool}

theorem active (l : 2≤n) (f : Arrival x n 23 (6+29*k))
    (s : Strip x n 2075 (sensor a)) : Tile.Ready (frame x 6) n k a := by
  have c := (sense a).still s (t:=6) (fun i h => f.prior i (by omega))
  rw [show 6%29=6 by rfl] at c
  have u : Packed (frame x 6) n 0 [false,false] :=
    ⟨(c.take (by decide : 715≤2075)).residue (layout a).1,
      ((c.drop (by decide : 715≤2075)).take (by decide : 715≤2075-715)).residue
        (layout a).2.1,trivial⟩
  have v := Rearm.ready f
  have d : Arrival (frame x 6) (n+1430) 10 (976+29*k) := by
    have h := (v.through (u:=[false,false]) (v:=[]) l u).1
    rw [show Carrier29.cost [false,false]=976 by decide,Nat.add_comm (29*k)] at h
    exact h
  have e : Before (frame x 6) (n+1430) 10 976 := fun i h => d.prior i (by omega)
  have q := Rim.amplify (i:=0) (r:=2) l v.active (v.packed u) (by decide)
  rw [←Ruler.add,Nat.add_comm (29*k),Ruler.add] at q
  have y : Strip (frame x 6) (n+1430) 645 (Tile.start a) :=
    (c.drop (by decide : 1430≤2075)).residue (layout a).2.2
  exact ⟨(Tile.frontPass a).carries y e,Rearm.ready d,q,
    (Tile.frontPass a).ready y e (Tile.positions a).1⟩

theorem route (l : 2≤n) (f : Arrival x n 23 (6+29*k)) (s : Strip x n 2075 (sensor a))
    (w : Strip x (n+2075) 763 (code b)) :
    (∀i≤k,frame x (1025+29*i) (-↑(n+1492:Nat))=(decide (i=k) && a)) ∧
    Pair.Signal x (n+2838) 16 (2043+29*k) (some (Logic.output a b)) := by
  have u := active l f s
  have e := (sense a).carries s (t:=6) (fun i h => f.prior i (by omega))
  have m := Pilot.compose 9 6 15 e (by decide) u.live
  rw [show 6+(1464+29*k)=1470+29*k by omega] at m
  have g := Logic.gate (b:=b) (by omega) m w (write b)
    (by rw [show (1470+29*k)%29=1470%29 by omega];exact openCode b) (by omega)
  rw [show 1470+29*k+573=2043+29*k by omega] at g
  refine ⟨?_,g⟩
  intro i h
  have z := u.output _ h
  rw [←Ruler.add,show 6+(1019+29*i)=1025+29*i by omega] at z
  exact z

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route
end Rule30.LampStop.Carrier29.Rim
