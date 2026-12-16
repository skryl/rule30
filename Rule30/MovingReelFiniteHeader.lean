import Rule30.MovingReelFiniteWest

/-! An even distance now sets a common absolute period-101 background. -/
namespace Rule30.MovingReel
namespace Retry
namespace Finite
open CyclicScan HiddenTile HiddenTile.Holly.Home
open Two.Feedback.Control
open Routing.Op (LeftEq Pins preserve)
open ForwardLoom.Braid (view view_run)

open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Queue.Binary (age)
open Ruler (frame)
open DoubleTape (Returns)
open Copper.Fuse (count epoch)
set_option maxRecDepth 5000

variable (n k : Nat) (v : Bool)

def length :=
  let t := 128*epoch n true
  let b := 4*(t+24)+100
  b+2*((5*((t+41+10*b+speed*k+1103+74)%101))%101)

def dock : Dock where
  r := Copper.Dart.sample (count n)
  bound := 29-Copper.Dart.edge (count n)
  pos := by have := Copper.Dart.below (count n);omega
  stop i l := Copper.Flag.quietEast _ (by change 29<Copper.Dart.edge (count n)+i;omega)
  time := 128*epoch n true
  m := length n k
  room := by unfold length;dsimp only;omega
  even := by unfold length;dsimp only;omega

def row := seed (dock n k) k v
def top := (dock n k).head+12-Copper.Dart.edge (count n)

theorem right : 0≤(dock n k).head := by
  have h := (dock n k).room
  unfold Dock.head Dock.pin dest;omega

theorem positive : 0<top n k := by
  have h := right n k
  have g := Copper.Dart.below (count n)
  unfold top;omega

theorem upper : Top (frame (row n k v) (dock n k).time) (top n k) Copper.Flag.raw := by
  intro j
  have z := Copper.Dart.below (count n)
  rw [frame,row,mounted,board,if_neg (by unfold top Dock.head;omega),Dock.east _ _ _ (by unfold top Dock.head;omega)]
  change Copper.Flag.anchor (Copper.Dart.edge (count n)+
    (top n k+↑j+↑(dock n k).time-(dock n k).pin))=_
  rw [show Copper.Dart.edge (count n)+(top n k+↑j+↑(dock n k).time-(dock n k).pin)=12+↑j by
    unfold top Dock.head;omega,Copper.Flag.crown]

theorem literal : Top (row n k v) (top n k) Copper.Flag.raw := by
  let x := row n k v
  let t := (dock n k).time
  have h : Returns (frame x t) (top n k) 128 := Copper.Flag.topReturn (upper n k v)
  have u : Returns (frame x t) (top n k) t := by
    intro i l
    have w := h.repeatAt (epoch n true) 0 i l
    rw [Nat.add_zero,Ruler.origin] at w
    exact w
  have e : Edge.Finite x := finite (dock n k) k v
  have w := Edge.previous (e.frame t) e u
  intro j
  rw [show row n k v=x by rfl,←w _ (by omega)]
  exact upper n k v j


theorem far : 102≤(dock n k).m := by
  change 102≤length n k
  unfold length;dsimp only;omega

theorem synchronized : launch (dock n k) k%101=27 := by
  unfold launch lead dock length
  dsimp only
  omega

theorem fixed (i : Int) (l : i≤cut (launch (dock n k) k)) : row n k v i=bit i := by
  rw [row,western _ _ _ _ l,field101,westPhase]
  have h := synchronized n k
  apply bit.same
  omega

end Finite
end Retry
end Rule30.MovingReel
