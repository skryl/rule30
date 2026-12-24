import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteTreeRead

/-! One finite installation. The two periodic backgrounds have fixed absolute phases. -/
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


namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Branching

open Rearm (West)

variable {d : Nat}

def bare (p : Tree d) (fire : Bool) : Row := fun i =>
  if i≤ -2 then wire (fill p) sky (-i-2).toNat
  else Tile.Board.seed Tile.Board.ordinary [] fire i

def start (p : Tree d) (fire : Bool) :=
  Sensor.translate (bare p fire) (-↑(move d))

theorem install (p : Tree d) (fire : Bool) :
    West (bare p fire) 2=wire (fill p) sky := by
  funext i
  change bare p fire (-↑(2+i:Nat))=_
  rw [bare,if_pos (by omega),show (-(-↑(2+i:Nat))-2:Int).toNat=i by omega]

theorem east (p : Tree d) (fire : Bool) (i : Int) (h : -1≤i) :
    bare p fire i=Tile.Board.seed Tile.Board.ordinary [] fire i := if_neg (by omega)

theorem fire (p : Tree d) : Arrival (bare p true) 2 23 (6+29*0) :=
  Meter.same (Tile.Board.active Tile.Board.ordinary (x:=[]) (m:=0) rfl) (east p true)

theorem dark (p : Tree d) : Quiet (bare p false) 2 23 := by
  intro t
  have h := Tile.Board.quiet Tile.Board.ordinary (x:=[]) (m:=0) rfl t
  rw [Quad.Pulse.Beat.Toggle.trit] at h ⊢
  rw [Ruler.same (east p false) _ _ (by omega),Ruler.same (east p false) _ _ (by omega)]
  exact h

theorem right (p : Tree d) (b : Bool) (i : Int) (l : 19+↑(move d)≤i) :
    start p b i=Wall.eastern 0 i := by
  have q := (phase d).1
  rw [start,Sensor.translate,east _ _ _ (by omega),
    Tile.Board.right _ _ (m:=0) rfl _ (by simp;omega)]
  unfold Wall.eastern
  rw [show (i+ -↑(move d)-↑(715*0:Nat)+1)%35=(i-↑(715*0:Nat)+1)%35 by omega]

theorem left (p : Tree d) (b : Bool) (i : Int)
    (l : i≤ -2-↑(rays (fill p)-move d:Nat)) :
    start p b i=sky (-i-2).toNat := by
  obtain ⟨e,f⟩ := fixed p
  have g := congrFun (suffix (install p b)) (-i-2-↑(rays (fill p)-move d:Nat)).toNat
  change bare p b (-↑(2+rays (fill p)+(-i-2-↑(rays (fill p)-move d:Nat)).toNat:Nat))=_ at g
  rw [show (-↑(2+rays (fill p)+(-i-2-↑(rays (fill p)-move d:Nat)).toNat:Nat):Int)=
    i+ -↑(move d) by omega] at g
  rw [start,Sensor.translate,g,sky,Tile.Board.west,Tile.Board.west,
    show (-i-2-↑(rays (fill p)-move d:Nat)).toNat%3741=(-i-2).toNat%3741 by omega]
  rfl

theorem trigger (p : Tree d) (i : Int) :
    start p true i=(if i=8+↑(move d) then false else start p false i) ∧
    start p false (8+↑(move d))=true := by
  have h := Tile.Board.control Tile.Board.ordinary [] (i+ -↑(move d))
  have a : Tile.Board.pin []=8 := by decide
  rw [a] at h
  unfold start Sensor.translate
  rw [show 8+↑(move d)+ -↑(move d)=(8:Int) by omega,east _ false 8 (by decide)]
  refine ⟨?_,h.2⟩
  by_cases l : -1≤i+ -↑(move d)
  · rw [east _ _ _ l,east _ _ _ l,h.1]
    simp only [show i+ -↑(move d)=8 ↔ i=8+↑(move d) by omega]
  rw [if_neg (show i≠8+↑(move d) by omega),bare,bare,if_pos (by omega),if_pos (by omega)]

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Branching
end Rule30.LampStop.Carrier29.Rim
