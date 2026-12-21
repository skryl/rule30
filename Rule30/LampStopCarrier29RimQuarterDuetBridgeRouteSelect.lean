import Rule30.LampStopCarrier29RimQuarterDuetBridgeRoute

/-! The output marker and its next relative count.
The test for the selected bit uses the first occurrence of either
word on the very same interval. The ray of the new marker, its date
relative to the hit and its remaining lag are independent of the
old date and of the address. -/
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
open Rearm (West)

def install (r : Nat) (v : Cells) := line r (port (Board.west v))
def input (x : Row) (n r : Nat) :=
  Sensor.translate (frame x (344*r+138)) (-↑(n+481*r+197:Nat))

structure Selected (x : Row) (t : Nat) (b : Bool) (v : Cells) : Prop where
  first : Response x t b
  active : ∀e : Bool,Pair.Signal (frame (Tile.change (run x t) e) 445) 1052 0 0 (some (b ^^ e))
  count : ∀e : Bool,let z := frame (Tile.change (run x t) e) 1620
                    Arrival z 2718 0 (29*(b ^^ e).toNat) ∧ Tile.Stock z 2718 v

variable {x : Row} {n k r j t : Nat} {a b : Bool} {v : Cells}

theorem Selected.flag (g : Selected x t b v) :
    Pair.Signal (frame (run x t) 445) 1052 0 0 (some b) := by
  simpa only [Tile.change,Bool.false_eq_true,if_false,Bool.xor_false] using g.active false

theorem Selected.contact (g : Selected x t b v) : run x (t+445) (-606)=(!b) := by
  have h := g.flag.contact.1
  rw [Ruler.origin,Ruler.frame,←run_add] at h
  exact h

theorem Selected.next (g : Selected x t b v) :
    let z := frame (run x t) 1620
    Arrival z 2718 0 (29*b.toNat) ∧ Tile.Stock z 2718 v := by
  simpa only [Tile.change,Bool.false_eq_true,if_false,Bool.xor_false] using g.count false

theorem Selected.act (g : Selected x t b v) :
    run x (t+2639) (-1571)=(!b && v 0) := by
  have h := (g.next.2.atCell (by decide) g.next.1 0).output 0 (Nat.zero_le _)
  change frame (frame (run x t) 1620) 1019 (-↑(2718+1492:Nat))=(decide (0=b.toNat) && v 0) at h
  rw [←Ruler.add,Ruler.frame,←run_add,show ∀b : Bool,decide (0=b.toNat)=(!b) by decide] at h
  exact h

theorem choose (h : Fresh x 2 v) (a : Arrival x 2 23 (6+29*address v j)) :
    Selected x (Tile.date j) (v j) (suffix v j) := by
  refine ⟨h.response (Board.stocked v [] false) (Board.quiet _ (m:=0) rfl) a,?_,h.restart a⟩
  intro e
  have f := (h.live (by decide) a j).flag e
  rw [Tile.onward,Tile.aligned,show 2+3741*j+2075=1052+Tile.date j by unfold Tile.date;omega] at f
  refine ⟨rfl,by omega,?_⟩
  intro i l
  have z := f.active i l
  rw [Ruler.origin,Tile.trace] at z
  rw [Ruler.origin]
  exact z

theorem Live.enter (g : Live x n k a (install r v)) :
    Fresh (input x n r) 2 v ∧ Arrival (input x n r) 2 23 (6+29*(k+r*a.toNat)) := by
  unfold install at g
  obtain ⟨u,h⟩ := g.travel.gate
  rw [←Ruler.add] at h u
  rw [show n+481*r+199=2+(n+481*r+197) by omega] at u
  refine ⟨?_,Wall.initial u⟩
  intro i m l
  change input x n r (-↑(2+3741*i+m:Nat))=_
  rw [input,Sensor.translate,
    show (-↑(2+3741*i+m:Nat):Int)+(-↑(n+481*r+197:Nat))=
      -↑(n+481*r+199+(3741*i+m):Nat) by omega]
  change West (frame x (344*r+138)) (n+481*r+199) (3741*i+m)=_
  rw [h,Board.west,show (3741*i+m)/3741=i by omega,show (3741*i+m)%3741=m by omega]

theorem Live.select (g : Live x n k a (install r v)) (e : k+r*a.toNat=address v j) :
    Selected (input x n r) (Tile.date j) (v j) (suffix v j) := by
  obtain ⟨f,h⟩ := g.enter
  rw [e] at h
  exact choose f h

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route
end Rule30.LampStop.Carrier29.Rim
