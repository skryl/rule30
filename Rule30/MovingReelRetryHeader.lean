import Rule30.MovingReelRetryMeasure

/-! Fit the Flag header to the ordinary moving row. The auxiliary
counting row only completes the western field, outside the region
to be sampled by the finite ranks. -/
namespace Rule30.MovingReel
namespace Retry
namespace Bridge
open Rotor.Front.Pair.Compass
open Queue.Tower.Sentry.Canal
open Queue.Fast (Clock Top)
open Queue.Binary (age)
open Ruler (frame)
open DoubleTape (Returns)
open Copper.Fuse (count epoch)
set_option maxRecDepth 5000

variable (n : Nat) (v : Bool)

def word := Copper.Fuse.input n v true
def depth := (age 0 (word n false)).log2+(age 0 (word n true)).log2+18*count n+3
def length := 4*(128*epoch n true+24+128*2^depth n)+100

def dock : Dock where
  r := Copper.Dart.sample (count n)
  bound := 29-Copper.Dart.edge (count n)
  pos := by have := Copper.Dart.below (count n);omega
  stop i l := Copper.Flag.quietEast _ (by change 29<Copper.Dart.edge (count n)+i;omega)
  time := 128*epoch n true
  m := length n
  room := by unfold length;omega
  even := by unfold length;omega

def row := (dock n).initialRow v
def top := (dock n).head+12-Copper.Dart.edge (count n)

theorem right : 0≤(dock n).head := by
  have h := (dock n).room
  unfold Dock.head Dock.pin dest;omega

theorem positive : 0<top n := by
  have h := right n
  have g := Copper.Dart.below (count n)
  unfold top;omega

theorem upper : Top (frame (row n v) (dock n).time) (top n) Copper.Flag.raw := by
  intro j
  have z := Copper.Dart.below (count n)
  rw [frame,row,Dock.mounted,Dock.east _ _ _ (by unfold top Dock.head;omega)]
  change Copper.Flag.anchor (Copper.Dart.edge (count n)+
    (top n+↑j+↑(dock n).time-(dock n).pin))=_
  rw [show Copper.Dart.edge (count n)+(top n+↑j+↑(dock n).time-(dock n).pin)=12+↑j by
    unfold top Dock.head;omega,Copper.Flag.crown]

theorem literal : Top (row n v) (top n) Copper.Flag.raw := by
  let x := row n v
  let t := (dock n).time
  have h : Returns (frame x t) (top n) 128 := Copper.Flag.topReturn (upper n v)
  have u : Returns (frame x t) (top n) t := by
    intro i l
    have w := h.repeatAt (epoch n true) 0 i l
    rw [Nat.add_zero,Ruler.origin] at w
    exact w
  have e : Edge.Finite x := (dock n).finite v
  have w := Edge.previous (e.frame t) e u
  intro j
  rw [show row n v=x by rfl,←w _ (by omega)]
  exact upper n v j

theorem fixed : Top ((dock n).countRow v) (top n) Copper.Flag.raw := by
  intro j
  rw [Dock.same _ _ _ (by have := positive n;omega)]
  exact literal n v j

def gauge : Clock where
  x := (dock n).countRow v
  d := top n
  P := 128
  E := age 0 (word n v)
  B j := (top n-(dock n).floor j).toNat
  H := Copper.Flag.topReturn (fixed n v)
  L j := by
    have h := positive n
    rw [show top n-↑(top n-(dock n).floor j).toNat=(dock n).floor j by unfold Dock.floor;omega]
    exact (dock n).slip v j

theorem fromTop (c : Clock) (h : Top c.x c.d Copper.Flag.raw) :
    Queue.Binary.Loaded c Copper.Flag.program := by
  rw [Queue.Binary.Loaded,Queue.Binary.table,show (Queue.Fast.raw Copper.Flag.program).length=18 by decide]
  have r : (List.ofFn fun i : Fin 18 => Copper.Flag.raw.testBit i.val)=
      Queue.Fast.raw Copper.Flag.program := by decide
  apply Eq.trans _ r
  apply congrArg List.ofFn
  funext i
  exact h i.val

theorem table : Queue.Binary.Loaded (gauge n v) Copper.Flag.program :=
  fromTop _ (fixed n v)

theorem address : (gauge n v).tap (count n+1)=(dock n).head :=
  ((gauge n v).change _).unique (Copper.GuardMeet.transfer ((dock n).flip v)
    (fun i l => (dock n).same v i (by have := right n;omega)))

end Bridge
end Retry
end Rule30.MovingReel
