import Rule30.DoubleRelayBobbinTrackPostTocsinPause

/-! The transport and the reset share one row. Every trip
starts and ends at the same bit at 166. -/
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

def core (y : Row) := issue 4 (issue 4 (issue 4 y))
def post (y : Row) := prepare 0 2 (Gate.target (core y))
def lay (d : Order) (y : Row) := post (order d y)
def gate (x y : Row) (v : Bool) := Port (view x 162) y v
def report (x : Row) (j : Nat) := run x (198294+17982*j) (-884)

variable {x y : Row} {v : Bool} {d : Order}

theorem site (g : gate x y v) : x 166=v := (window g).2.2.2.2

theorem approached (g : gate x (post y) v) :
    Armed (run x 129202) (core y) (Gate.branch v) := by
  have s := ship (n:=0) (k:=2) (y:=Gate.target (core y)) g
  have h := approach (y:=core y) s
  have w : view (run (trip 0 (view x 162) 2) 482) (-160)=run x 129202 := by
    funext j
    rw [trip,HiddenTile.Fir.view_run,view,view,←run_add,HiddenTile.Fir.view_run,view,
      show (162:Int)+(-↑(2:Nat)+(-160+j))=j by omega]
    rfl
  rwa [w] at h

theorem driven (g : gate x (post y) v) : Armed (run x 180310) y (pending v) := by
  have a := approached g
  unfold core at a
  have z := returned (returned (returned a))
  have e : turn 4 (turn 4 (turn 4 (Gate.branch v)))=pending v := by
    cases v <;> decide +kernel
  rw [e,←run_add,←run_add,←run_add] at z
  exact z

theorem visit (g : gate x (lay d y) v) :
    gate (run x (duration d)) y (update d.invert v) := by
  have h := reset (d:=d) (y:=y) (driven g)
  rw [←run_add,show 180310+charge d=duration d by unfold charge duration;omega] at h
  exact h

theorem orderRead (g : gate x (lay d y) v) (j : Nat) (l : j≤d.waits) :
    report x j=decide (j=d.waits) := by
  have h := lamp (k:=d.waits) (a:=d.invert) (y:=y) (driven g) j l
  rwa [blink,←run_add,show 180310+look j=198294+17982*j by unfold look;omega] at h

theorem release (g : gate x (lay d y) v) :
    (∀j<d.waits,report x j=false) ∧ report x d.waits=true := by
  constructor
  · intro j l
    rw [orderRead g _ (by omega),decide_eq_false (by omega)]
  rw [orderRead g _ (Nat.le_refl _),decide_eq_true rfl]

end Rule30.DoubleRelay.Bobbin.Track.Post.Tocsin
