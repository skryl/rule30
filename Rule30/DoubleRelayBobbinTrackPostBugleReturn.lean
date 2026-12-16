import Rule30.DoubleRelayBobbinTrackPostBugleRoad

/-! Return an updated physical gate and any chosen continuation.
The same number of western sites is consumed as ticks elapsed. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bugle
open TrackChime
open TrackChime.Courier
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Holly.Home.Sixteen renaming Ready → Armed
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 1800
open Tocsin (pending update wait paused Uses compose plain sizeWait sizeGate)

variable {x y : Row} {i : Nibble} {a b v : Bool} {d : Order} {k : Nat}

private theorem finalLeg {i j k l : Nat}
    (h : Armed x (issue i (issue j (issue k (back l y)))) (pending v))
    (z : i+j+k+l=25)
    (e : turn l (turn k (turn j (turn i (pending v))))=Courier.label (update b v)) :
    gate (run x 70518) y (update b v) := by
  have q := landing (returned (returned (returned h)))
  rw [←run_add,←run_add,←run_add,e,
    show Apex.period i+(Apex.period j+(Apex.period k+(Apex.period l+1600)))=70518 by
      unfold Apex.period;omega] at q
  exact collect q

theorem lastLeg (h : Armed x (endTurn a b y) (pending v)) :
    gate (run x 70518) y (update b v) := by
  cases a <;> cases b
  · exact finalLeg (i:=0) (j:=11) (k:=5) (l:=9) h rfl (by cases v <;> decide +kernel)
  · exact finalLeg (i:=1) (j:=7) (k:=4) (l:=13) h rfl (by cases v <;> decide +kernel)
  · exact finalLeg (i:=6) (j:=1) (k:=3) (l:=15) h rfl (by cases v <;> decide +kernel)
  · exact finalLeg (i:=6) (j:=2) (k:=3) (l:=14) h rfl (by cases v <;> decide +kernel)

theorem visit (h : gate x (lay d y) v) :
    gate (run x (duration d)) y (update d.invert v) := by
  have u := start (y:=beginTurn d.admitHigh (wait d.waits (endTurn d.admitLow d.invert y))) h
  have s := lastLeg (paused (firstLeg u))
  rw [←run_add,←run_add,←run_add,
    show 482+(67628+(17982*d.waits+70518))=duration d by unfold duration;omega] at s
  exact s

theorem sizeBack (k : Nat) : Uses (Apex.period k+1440) (back k) := by
  intro x y j l h
  apply route_same reader (Apex.distance k+160) l
  intro t a b
  apply home.cut b
  intro v c d
  apply carry_same k d
  intro r u z
  have e : reader.width=1661 := rfl
  exact h r (by unfold Apex.distance at a;unfold Apex.period;omega) z

theorem sizeStart (a : Bool) : Uses 67628 (beginTurn a) := by
  cases a
  · exact compose (plain 5) (compose (plain 0) (compose (plain 4) (plain 1)))
  exact compose (plain 5) (compose (plain 1) (compose (plain 0) (plain 4)))

theorem sizeEnd (a b : Bool) : Uses 70358 (endTurn a b) := by
  cases a <;> cases b
  · exact compose (plain 0) (compose (plain 11) (compose (plain 5) (sizeBack 9)))
  · exact compose (plain 1) (compose (plain 7) (compose (plain 4) (sizeBack 13)))
  · exact compose (plain 6) (compose (plain 1) (compose (plain 3) (sizeBack 15)))
  · exact compose (plain 6) (compose (plain 2) (compose (plain 3) (sizeBack 14)))

theorem support (d : Order) : Uses (duration d) (lay d) := by
  rw [show duration d=642+(67628+(17982*d.waits+70358)) by unfold duration;omega]
  exact compose sizeGate (compose (sizeStart d.admitHigh)
    (compose (sizeWait d.waits) (sizeEnd d.admitLow d.invert)))

end Rule30.DoubleRelay.Bobbin.Track.Post.Bugle
