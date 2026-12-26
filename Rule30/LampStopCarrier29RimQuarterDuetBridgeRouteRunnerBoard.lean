import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerRead

/-! The whole station has fixed periodic exteriors. A
same-size and same-population pair with the same final marker
selects distinct answers solely by its intermediate charges. -/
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

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner

open Rearm (West)
open Tile.Memory (Table)
open Tile.Board (ordinary)

theorem space (z : Table) (w u : List Bool) (a b : Bool) (i : Int) :
    board z w u a b i=raw z w u a b (i-22087-↑(119455*u.length:Nat)) := by
  rw [board,station,Sensor.translate,Sensor.translate,show boot 150=55245 by decide,
    show width 150=77332 by decide]
  congr 1

theorem east (z : Table) (w u : List Bool) (a b : Bool) (i : Int)
    (e : 22106+↑(119455*u.length:Nat)+↑(290290*w.length:Nat)≤i) :
    board z w u a b i=Wall.eastern 0 (i-22087) := by
  rw [space,raw,right a _ (Table.length w) _ (by rw [Table.length];omega)]
  unfold Wall.eastern
  rw [show (i-22087-↑(119455*u.length:Nat)-↑(715*0:Nat)+1)%35=
      (i-22087-↑(715*0:Nat)+1)%35 by omega]

theorem stored (z : Table) (w u : List Bool) (a b : Bool) :
    West (raw z w u a b) (2077+119455*u.length+75257)=Tile.Board.west
      (Tile.Memory.cells (store z w u)) := by
  have y := (cut (road z w u a b)).2
  rw [supply] at y
  have h := (fromPads (fromUses y).2).2
  rw [show compensate 150=3 by decide,show 2077+119455*u.length+763+199+481*150+715*3=
    2077+119455*u.length+75257 by omega] at h
  exact h

theorem west (z : Table) (w u : List Bool) (a b : Bool) (i : Int)
    (e : i≤ -55247-↑(14964*(pad w u+z.length):Nat)) :
    board z w u a b i=Tile.Board.west ordinary (-i-55247).toNat := by
  have h := congrFun (stored z w u a b) (-i-55247).toNat
  change raw _ _ _ _ _ (-↑(2077+119455*u.length+75257+(-i-55247).toNat:Nat))=_ at h
  have d : (store z w u).length≤(-i-55247).toNat/3741/4 := by
    simp only [store,List.length_append,List.length_replicate]
    omega
  rw [show (-↑(2077+119455*u.length+75257+(-i-55247).toNat:Nat):Int)=
    i-22087-↑(119455*u.length:Nat) by omega] at h
  rw [space,h,Tile.Board.west,Tile.Memory.cells,List.getElem?_eq_none d]
  rfl

theorem signal (z : Table) (w u : List Bool) (a b : Bool) (j : Nat) (d : j≤u.length) :
    let t := 1470+29*(3416*(2*w.length)+(Table.slots w).count true+3000*j+
      150*total (stream u) a j)
    let i : Int := 20011+↑(119455*u.length:Nat)-↑(119455*j:Nat)+↑t
    run (board z w u a b) t i=(!bit (stream u) a j) := by
  have h := (path z w u a b j d).contact.1
  rw [Ruler.frame] at h
  dsimp only
  rw [board,station,Sensor.move,Sensor.move,show boot 150=55245 by decide,
    show width 150=77332 by decide]
  exact Eq.trans (congrArg (run (raw z w u a b) _) (by omega)) h

/-- Both tapes contain two ones. Both return the marker low at cut
four. The two intermediate sums are one and two, respectively. -/
theorem history :
    let u := [true,true,false,false]
    let v := [true,false,true,false]
    let z : Table := [(false,false),(true,true),(false,true)]
    let x := board z [] u false false
    let y := board z [] v false false
    u.count true=v.count true ∧
    bit (stream u) false 4=bit (stream v) false 4 ∧
    last u false false=last v false false ∧
    arm [] u false false=1 ∧ arm [] v false false=2 ∧
    Tile.Response x 1268354 true ∧ Tile.Response y 1283318 false ∧
    run x (1268354+2639) (-1571)=false ∧ run y (1283318+2639) (-1571)=true := by
  dsimp only
  have h := execute (w:=[]) (u:=[true,true,false,false]) (a:=false) (b:=false)
    (z:=[(false,false),(true,true),(false,true)]) (by decide)
  have g := execute (w:=[]) (u:=[true,false,true,false]) (a:=false) (b:=false)
    (z:=[(false,false),(true,true),(false,true)]) (by decide)
  exact ⟨rfl,rfl,rfl,rfl,rfl,h.1,g.1,h.2.2,g.2.2⟩

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
