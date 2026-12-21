import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteTable

/-! The input is a finite patch in two fixed backgrounds.
Changing the trigger changes just one initial site. The selector
bit is computed before the variable displacement. Its physical
contact and the first answer are on the same orbit. -/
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

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Table

open Tile.Memory (Table)

def base (w : List Bool) := 150*(23*(2*w.length)+2*w.count true)

theorem location (z : Table) (w : List Bool) (a b fire : Bool) (i : Int) :
    start z w a b fire i=initial z w a b fire (i-22087) := by
  rw [start,station,Sensor.translate,show boot 150=55245 by decide,
    show width 150=77332 by decide,show (↑(55245:Nat):Int)-↑(77332:Nat)= -22087 by decide]
  rfl

theorem right (z : Table) (w : List Bool) (a b fire : Bool) (i : Int)
    (l : 22106+↑(290290*w.length:Nat)≤i) :
    start z w a b fire i=Wall.eastern 0 (i-22087) := by
  rw [location]
  exact Route.right _ _ _ _ _ (length w) _ (by rw [length];omega)

theorem left (z : Table) (w : List Bool) (a b fire : Bool) (i : Int)
    (l : i≤ -55247-↑(3741*(4*(46*w.length+z.length)):Nat)) :
    start z w a b fire i=Tile.Board.west Tile.Board.ordinary (-i-55247).toNat := by
  have f (j : Nat) (h : 4*(46*w.length+z.length)≤j) : store z w.length j=true := by
    have g : (Tile.Memory.pack z (2*w.length)).length≤j/4 := by
      simp only [Tile.Memory.pack,List.length_append,List.length_replicate]
      omega
    rw [store,Tile.Memory.cells,List.getElem?_eq_none g]
  have g := Route.left a b 150 (slots w) fire f (i-22087) (by rw [show width 150=77332 by decide];omega)
  rw [show width 150=77332 by decide,show -(i-22087)-2-↑(77332:Nat)= -i-55247 by omega] at g
  rw [location]
  exact g

theorem trigger (z : Table) (w : List Bool) (a b : Bool) (i : Int) :
    let j := (22095:Int)+↑(290290*w.length:Nat)
    start z w a b true i=(if i=j then false else start z w a b false i) ∧
    start z w a b false j=true := by
  have h := Tile.Board.control (store z w.length) (slots w) (i-22087)
  have l := length w
  let j := (22095:Int)+↑(290290*w.length:Nat)
  have e : Tile.Board.pin (slots w)=j-22087 := by unfold Tile.Board.pin j;omega
  simp only [e,show i-22087=j-22087 ↔ i=j by omega] at h
  dsimp only
  rw [location,location,location,initial,initial,east _ _ _ _ _ _ (j-22087) (by unfold j;omega)]
  refine ⟨?_,h.2⟩
  by_cases u : -1≤i-22087
  · rw [east _ _ _ _ _ _ _ u,east _ _ _ _ _ _ _ u]
    exact h.1
  rw [if_neg (show i≠j by unfold j;omega),board,board,if_pos (by omega),if_pos (by omega)]

theorem silent (z : Table) (w : List Bool) (a b : Bool) (t : Nat) :
    ¬Tile.answer (run (start z w a b false) t) :=
  Route.silent a b 150 _ (length w) (by decide) t

theorem selectBit (z : Table) (w : List Bool) (a b : Bool) :
    let x := start z w a b true
    let k := base w
    (∀i≤k,run x (1025+29*i) (21618+↑(29*i:Nat))=(decide (i=k) && a)) ∧
    run x (2043+29*k) (21291+↑(29*k:Nat))=(!Logic.output a b) := by
  obtain ⟨s,f,_⟩ := compute a b 150 (store z w.length) (length w)
  rw [weight] at s f
  have h := f.contact.1
  rw [Ruler.frame] at h
  dsimp only [base,start,station]
  rw [show boot 150=55245 by decide,show width 150=77332 by decide]
  constructor
  · intro i p
    have e := s i p
    rw [Ruler.frame] at e
    rw [Sensor.move,show (21618:Int)+↑(29*i:Nat)+(↑(55245:Nat)-↑(77332:Nat))=
      -1494+↑(1025+29*i:Nat) by omega]
    exact e
  rw [Sensor.move]
  rw [←h,initial]
  congr 1
  omega

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Table
end Rule30.LampStop.Carrier29.Rim
