import Rule30.DoubleRelayBobbinTrackPostTocsinPeriod
import Rule30.TagRelayApexBeaconFrame

/-! Synchronized launch choices. Either raw value can be admitted
or suppressed. Neither choice adds a guard beyond the five gate bits. -/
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

structure Order where
  waits : Nat
  invert : Bool
  admitHigh : Bool
  admitLow : Bool

def admits (d : Order) (v : Bool) := if v then d.admitHigh else d.admitLow

def beginTurn (a : Bool) (y : Row) :=
  if a then issue 5 (issue 1 (issue 0 (issue 4 y)))
  else issue 5 (issue 0 (issue 4 (issue 1 y)))

def back (k : Nat) (y : Row) :=
  route reader (Apex.distance k+160) (Apex.supply (carry k y))

def endTurn (a b : Bool) (y : Row) :=
  if a then
    if b then issue 6 (issue 2 (issue 3 (back 14 y)))
    else issue 6 (issue 1 (issue 3 (back 15 y)))
  else
    if b then issue 1 (issue 7 (issue 4 (back 13 y)))
    else issue 0 (issue 11 (issue 5 (back 9 y)))

def lay (d : Order) (y : Row) :=
  Gate.target (beginTurn d.admitHigh (wait d.waits (endTurn d.admitLow d.invert y)))

def duration (d : Order) := 138628+17982*d.waits

def gate (x y : Row) (v : Bool) := Port (view x 160) y v

variable {x y : Row} {i : Nibble} {a b v : Bool} {d : Order} {k : Nat}

theorem site (g : gate x y v) : x 164=v := (window g).2.2.2.2

theorem start (h : gate x (Gate.target y) v) :
    Armed (run x 482) y (Gate.branch v) := by
  have w : view (run (view x 160) 482) (-160)=run x 482 := by
    funext j
    rw [HiddenTile.Fir.view_run,view,view,show (160:Int)+(-160+j)=j by omega]
  have q := approach h
  rwa [w] at q

theorem firstLeg (h : Armed x (beginTurn a y) (Gate.branch v)) :
    Armed (run x 67628) y (pending v) := by
  cases a
  · change Armed x (issue 5 (issue 0 (issue 4 (issue 1 y)))) _ at h
    have q := returned (returned (returned (returned h)))
    have e : turn 1 (turn 4 (turn 0 (turn 5 (Gate.branch v))))=pending v := by
      cases v <;> decide +kernel
    rw [←run_add,←run_add,←run_add,e] at q
    exact q
  change Armed x (issue 5 (issue 1 (issue 0 (issue 4 y)))) _ at h
  have q := returned (returned (returned (returned h)))
  have e : turn 4 (turn 0 (turn 1 (turn 5 (Gate.branch v))))=pending v := by
    cases v <;> decide +kernel
  rw [←run_add,←run_add,←run_add,e] at q
  exact q

theorem landing (h : Armed x (back k y) i) :
    Armed (view (run x (Apex.period k+1600)) 160) y (turn k i) := by
  have e := home.arrived (n:=Apex.distance k+160) (y:=carry k y) h
    (by unfold Apex.distance;omega)
  have f := HiddenTile.Holly.Home.Sixteen.Ready.after (k:=k) (y:=y) e
  have w : HiddenTile.Holly.Home.Sixteen.orbit
      (view (run x (3782+10*(Apex.distance k+160))) (↑(Apex.distance k+160:Nat)-1291)) k=
      view (run x (Apex.period k+1600)) 160 := by
    funext j
    rw [HiddenTile.Holly.Home.Sixteen.orbit,HiddenTile.Fir.view_run,←run_add,view,view,view]
    unfold Apex.period Apex.distance
    congr 1 <;> omega
  rw [turn_phase]
  rwa [w] at f

end Rule30.DoubleRelay.Bobbin.Track.Post.Bugle
