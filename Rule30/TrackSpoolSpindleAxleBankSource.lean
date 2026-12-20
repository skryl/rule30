import Rule30.TrackSpoolSpindleAxleBankInput

/-!
One actual eight-phase word, one independently supplied command
bank, one stationary detector. The earlier projected source addresses
are retained after a single translation.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Bank
open Ruler (frame)
open HiddenTile.Ivy.Fifo (Word)
open Watch.Four.Rail.Fifo.Compact
set_option maxHeartbeats 1000000
set_option maxRecDepth 5800

def probe (P : Word) (r m q : Nat) := Reel.site (-8) r q-edge P r m
def eastSize (P w : Word) (r m : Nat) := Axle.width (edge P r m) (bound P w r m)

def system (P : Word) (r : Nat) (D : Reel.Plan) (a : Nat) (w : Word) (v : List Entry) (n : Nat) :=
  receiver (canonical P r D a w) (date P r D.width) v n
def ordinary (P : Word) (r : Nat) (D : Reel.Plan) (a : Nat) (w : Word) (v : List Entry) (n : Nat) :=
  view (layout (canonical P r D a w) (date P r D.width) v n) (-edge P r D.width)

variable {P w : Word} {r a q n : Nat} {D : Reel.Plan} {v : List Entry}

theorem selected (l : 2^r∣a) (o : Burst.odd a r=true) (g : P[q]?=some true) :
    Mark (canonical P r D a w) (date P r D.width) (Reel.tick r q) (eastSize P w r D.width)
      (probe P r D.width q) (Tap.bit w a) := by
  have e := connection (D:=D) (w:=w) a l o g
  have m := Reel.inside _ g
  refine ⟨⟨(exterior a l o g).1,Station.aligned _ _ _,Station.launch l o g⟩,?_,?_,?_,?_⟩
  · unfold date Reel.tick Reel.advance Reel.date;omega
  · unfold probe Reel.site Reel.start Reel.line axis edge Axle.line Reel.span
    omega
  · rw [canonical,focus,view,probe,
      show edge P r D.width+(Reel.site (-8) r q-edge P r D.width+6)=Reel.site (-8) r q+6 by omega]
    exact e.1
  intro d
  let y := frame (board P r D a w) (Reel.tick r q)
  let j := edge P r D.width
  let z := Reel.site (-8) r q
  have h : Reel.change (view y j) (z-j) d=view (Reel.change y z d) j := by
    funext i
    rw [Reel.change,HiddenTile.Cascade.set,view,view,Reel.change,HiddenTile.Cascade.set]
    by_cases k : i=z-j+6
    · rw [if_pos k,if_pos (by omega)]
    rw [if_neg k,if_neg (by omega)]
  rw [canonical,focus,probe,h,focus]
  have p := (e.2.2 d).2.2
  exact ⟨p.near,p.blank⟩

theorem same {i : Int} (l : edge P r D.width≤i) :
    ordinary P r D a w v n i=board P r D a w i := by
  rw [ordinary,view,openSide (by
    have p := ordered (date P r D.width) v.length;omega),
    plant,if_neg (by have := distances (date P r D.width) v.length;omega),canonical,view]
  congr 1
  omega

theorem installed (P : Word) (r : Nat) (D : Reel.Plan) (a : Nat) (w : Word)
    (v : List Entry) (n : Nat) : Tap.Bank (ordinary P r D a w v n) P r D a w := by
  intro i b e
  have g := Axle.installed P r D a w i b e
  have p : -8≤Tap.port P r D.width a i := by
    rw [Tap.port]
    split
    · omega
    unfold Reel.atLane
    have := Int.mul_nonneg (show 0≤(↑(Reel.pitch P r D.width):Int) by omega)
      (show 0≤(↑i:Int) by omega)
    omega
  constructor
  · intro k l
    rw [same (by unfold edge Axle.line;omega)]
    exact g.1 _ l
  intro k l
  have z : k<Reel.span P r D.width := by
    rw [Reel.size,D.size] at l
    exact l
  rw [same (by unfold edge Axle.line;omega)]
  exact g.2 _ l

theorem trigger (l : 2^r∣a) (o : Burst.odd a r=true) (g : P[q]?=some true) :
    let T := date P r D.width
    let u := Reel.tick r q
    Input (system P r D a w v n) u (probe P r D.width q+6+↑u-offset T v.length n) (Tap.bit w a) v :=
  (selected l o g).input v n

end Rule30.TrackSpool.Spindle.Axle.Bank
