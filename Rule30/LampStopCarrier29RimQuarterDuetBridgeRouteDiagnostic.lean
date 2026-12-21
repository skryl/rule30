import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteSkip

/-! Diagnostic in physical coordinates.
An optional inversion acts after the first raw gate has appeared.
The time and site of that gate are the same in both branches.
The two selected continuations use identical western data. -/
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

open Tile (Cells)

def site (r k : Nat) : Int := -469+↑(29*k:Nat)+↑(width r)-↑(boot r)

def edit (x : Row) (u : Int) (e : Bool) :=
  if e then fun i => if i=u then !(x i) else x i else x

def trial (x : Row) (r k : Nat) (e : Bool) :=
  edit (run (station x r) (1025+29*k)) (site r k) e

def resume (r : Nat) (v : Cells) (j : Nat) := 1018+delay r+29*Tile.lag v j

variable {x : Row} {v : Cells} {k r j i m : Nat} {w : List Bool}

theorem same (x : Row) (r k : Nat) :
    trial x r k false=run (station x r) (1025+29*k) := rfl

theorem test (x : Row) (r k : Nat) (e : Bool) :
    Pilot.flip (frame x (1025+29*k)) 1432 e=
      Sensor.translate (trial x r k e) (↑(1025+29*k:Nat)+↑(width r)-↑(boot r)) := by
  funext j
  have u : j+(↑(1025+29*k:Nat)+↑(width r)-↑(boot r))=site r k ↔ j= -↑(1432+62:Nat) := by
    unfold site;omega
  have y : run (station x r) (1025+29*k) (j+(↑(1025+29*k:Nat)+↑(width r)-↑(boot r)))=
      frame x (1025+29*k) j := by
    rw [station,Sensor.move,Ruler.frame]
    congr 1
    omega
  rw [Sensor.translate,trial,edit,Pilot.flip]
  cases e <;> simp only [Bool.false_eq_true,if_false,if_true,u,y]

theorem shiftFrame (x : Row) (d : Int) (t : Nat) :
    frame (Sensor.translate x d) t=Sensor.translate (run x t) (↑t+d) := by
  funext j
  rw [Ruler.frame,Sensor.move,Sensor.translate,Int.add_assoc]

theorem focusTrial (x : Row) (r : Nat) (v : Cells) (j : Nat) (e : Bool) :
    let k := Tile.address v j
    focus (frame (changed x 2 k e) (delay r)) (2+width r) v j=
      run (trial x r k e) (resume r v j) := by
  dsimp only
  rw [focus,changed,swapped,Tile.onward,Tile.tap,
    ←Ruler.add x,show 6+(1019+29*Tile.address v j)=1025+29*Tile.address v j by omega,
    test x r,←Ruler.add,←Ruler.add,←Ruler.add,
    show 445+(573+(delay r+29*Tile.lag v j))=resume r v j by unfold resume;omega,shiftFrame]
  funext d
  rw [Sensor.translate,Sensor.translate]
  have u := Tile.balance v j
  congr 1
  unfold resume delay boot
  omega

theorem afterEdit (a b : Bool) (r : Nat) (v : Cells) (l : w.length=203*m)
    (e : Bool) (p : 3416*m+w.count true=Tile.address v j)
    (f : Tile.address v j+r*(Logic.output (a ^^ e) b).toNat=Tile.address v (j+i)) :
    let x := board a b r v w true
    let z := trial x r (Tile.address v j) e
    Selected (run z (resume r v j)) (Tile.date i) (v (j+i)) (Tile.suffix v (j+i)) := by
  obtain ⟨g,h,_⟩ := full (west a b r v w true)
  obtain ⟨c,d,q,_⟩ := full (west a b r v w false)
  have z := disabled a b r v l
  have u := enabled a b r v l
  rw [p] at u
  have sa := (sense a).silent c z
  have sy := (write b).silent d sa
  obtain ⟨flag,t⟩ := throughGate (by decide) u g h sa
    (Tile.farther ((west _ _ _ _ _ true).trans (west _ _ _ _ _ false).symm) (by decide)) e
  obtain ⟨value,stock⟩ := q.drive sy flag t
  have y := selectAfter stock (by omega) value f
  have v' := focusTrial (board a b r v w true) r v j e
  dsimp only at v'
  rw [v'] at y
  exact y

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route
end Rule30.LampStop.Carrier29.Rim
