import Rule30.DoubleRelayBobbinTrackPostCueListen

/-! Equal-duration commands for returning a bit to the input
of the same two-hop flight. The left continuation is arbitrary. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Tocsin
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

structure Order where
  waits : Nat
  invert : Bool

def update (a v : Bool) := a ^^ v
def pending (v : Bool) : Nibble := if v then 15 else 14

def back (k : Nat) (y : Row) :=
  route reader (Apex.distance k+162) (Apex.supply (carry k y))

def arm (a : Bool) (y : Row) :=
  if a then issue 6 (issue 2 (issue 3 (back 14 y)))
  else issue 6 (issue 1 (issue 3 (back 15 y)))

def wait : Nat → Row → Row
  | 0,y => y
  | n+1,y => issue 15 (wait n y)

def order (d : Order) (y : Row) := wait d.waits (arm d.invert y)
def charge (d : Order) := 70538+17982*d.waits
def duration (d : Order) := 250848+17982*d.waits

variable {x y : Row} {i : Nibble} {a v : Bool} {d : Order} {k : Nat}

theorem lifted (h : Armed x (back k y) i) :
    Armed (view (run x (Apex.period k+1620)) 162) y (turn k i) := by
  have e := home.arrived (n:=Apex.distance k+162) (y:=carry k y) h
    (by unfold Apex.distance;omega)
  have f := HiddenTile.Holly.Home.Sixteen.Ready.after (k:=k) (y:=y) e
  have w : HiddenTile.Holly.Home.Sixteen.orbit
      (view (run x (3782+10*(Apex.distance k+162))) (↑(Apex.distance k+162:Nat)-1291)) k=
      view (run x (Apex.period k+1620)) 162 := by
    funext j
    rw [HiddenTile.Holly.Home.Sixteen.orbit,HiddenTile.Fir.view_run,←run_add,view,view,view]
    unfold Apex.period Apex.distance
    congr 1 <;> omega
  rw [turn_phase]
  rwa [w] at f

theorem restore (h : Armed x (arm a y) (pending v)) :
    Port (view (run x 70538) 162) y (update a v) := by
  cases a
  · change Armed x (issue 6 (issue 1 (issue 3 (back 15 y)))) _ at h
    have q := lifted (returned (returned (returned h)))
    have e : turn 15 (turn 3 (turn 1 (turn 6 (pending v))))=Courier.label (update false v) := by
      cases v <;> decide +kernel
    rw [←run_add,←run_add,←run_add,e] at q
    exact collect q
  · change Armed x (issue 6 (issue 2 (issue 3 (back 14 y)))) _ at h
    have q := lifted (returned (returned (returned h)))
    have e : turn 14 (turn 3 (turn 2 (turn 6 (pending v))))=Courier.label (update true v) := by
      cases v <;> decide +kernel
    rw [←run_add,←run_add,←run_add,e] at q
    exact collect q

theorem paused (h : Armed x (wait k y) (pending v)) :
    Armed (run x (17982*k)) y (pending v) := by
  induction k generalizing x with
  | zero => exact h
  | succ k ih =>
    rw [wait] at h
    have g := returned h
    have e : turn 15 (pending v)=pending v := by cases v <;> decide +kernel
    rw [e] at g
    rw [Nat.mul_succ,Nat.add_comm,run_add]
    exact ih g

theorem reset (h : Armed x (order d y) (pending v)) :
    Port (view (run x (charge d)) 162) y (update d.invert v) := by
  have w := restore (paused h)
  rw [←run_add,Nat.add_comm] at w
  exact w

end Rule30.DoubleRelay.Bobbin.Track.Post.Tocsin
