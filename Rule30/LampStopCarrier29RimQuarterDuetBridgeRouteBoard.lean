import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteStock

/-! Explicit finite initial data. The selector bits and the
table lie entirely to the west of the input. Once the displacement
is fixed, all finite programs have the same two exterior periods. -/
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
open Tile (Cells)

def board (a b : Bool) (r : Nat) (v : Cells) (w : List Bool) (fire : Bool) : Row := fun i =>
  if i≤ -2 then memory a b r v (-i-2).toNat
  else Carrier29.board fire w (i-↑(715*w.length:Nat))

variable {x : Row} {a b : Bool} {v : Cells} {r m j : Nat} {w : List Bool}

theorem west (a b : Bool) (r : Nat) (v : Cells) (w : List Bool) (fire : Bool) :
    West (board a b r v w fire) 2=memory a b r v := by
  funext i
  change board a b r v w fire (-↑(2+i:Nat))=_
  rw [board,if_pos (by omega),show (-(-↑(2+i:Nat))-2:Int).toNat=i by omega]

theorem east (a b : Bool) (r : Nat) (v : Cells) (w : List Bool) (fire : Bool)
    (i : Int) (e : -1≤i) :
    board a b r v w fire i=Tile.Board.seed v w fire i := by
  rw [board,Tile.Board.seed,if_neg (by omega),if_neg (by omega)]

theorem right (a b : Bool) (r : Nat) (v : Cells) (fire : Bool)
    (l : w.length=203*m) (i : Int) (e : 19+↑(715*w.length:Nat)≤i) :
    board a b r v w fire i=Wall.eastern 0 i :=
  (east _ _ _ _ _ _ i (by omega)).trans (Tile.Board.right v fire l i e)

theorem left (a b : Bool) (r : Nat) (w : List Bool) (fire : Bool)
    (l : ∀i≥j,v i=true) (i : Int) (e : i≤ -2-↑(width r)-↑(3741*j:Nat)) :
    board a b r v w fire i=Tile.Board.west Tile.Board.ordinary (-i-2-↑(width r)).toNat := by
  have g := congrFun (full (west a b r v w fire)).2.2.2 (-i-2-↑(width r)).toNat
  change board a b r v w fire (-↑(2+width r+(-i-2-↑(width r)).toNat:Nat))=_ at g
  rw [show (-↑(2+width r+(-i-2-↑(width r)).toNat:Nat):Int)=i by omega] at g
  rw [g,Tile.Board.west,l _ (by omega)]
  rfl

theorem enabled (a b : Bool) (r : Nat) (v : Cells) (l : w.length=203*m) :
    Arrival (board a b r v w true) 2 23 (6+29*(3416*m+w.count true)) :=
  Meter.same (Tile.Board.active v l) (east _ _ _ _ _ _)

theorem disabled (a b : Bool) (r : Nat) (v : Cells) (l : w.length=203*m) :
    Quiet (board a b r v w false) 2 23 := by
  intro t
  have e := east a b r v w false
  have h := Tile.Board.quiet v l t
  rw [Quad.Pulse.Beat.Toggle.trit] at h ⊢
  rw [Ruler.same e _ _ (by omega),Ruler.same e _ _ (by omega)]
  exact h

theorem compute (a b : Bool) (r : Nat) (v : Cells) (l : w.length=203*m) :
    let x := board a b r v w true
    let k := 3416*m+w.count true
    (∀i≤k,frame x (1025+29*i) (-1494)=(decide (i=k) && a)) ∧
    Pair.Signal x 2840 16 (2043+29*k) (some (Logic.output a b)) ∧
    Road x 2 r v := by
  obtain ⟨s,y,g,_⟩ := full (west a b r v w true)
  have h := route (by decide) (enabled _ _ _ _ l) s y
  exact ⟨h.1,h.2,g⟩

theorem selected (a b : Bool) (r : Nat) (v : Cells) (l : w.length=203*m)
    (e : 3416*m+w.count true+r*(Logic.output a b).toNat=Tile.address v j) :
    Selected (translate (board a b r v w true) 2 r) (Tile.date j) (v j) (Tile.suffix v j) := by
  obtain ⟨_,f,g⟩ := compute a b r v l
  exact g.select f e

theorem physical (x : Row) (r t : Nat) (i : Int) :
    run (translate x 2 r) t i=run x (boot r+t) (i+↑(boot r)-↑(width r)) := by
  have h : frame x (boot r)=Sensor.translate (run x (boot r)) ↑(boot r) := rfl
  rw [translate,Sensor.move,h,Sensor.move,run_add]
  congr 1
  omega

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route
end Rule30.LampStop.Carrier29.Rim
