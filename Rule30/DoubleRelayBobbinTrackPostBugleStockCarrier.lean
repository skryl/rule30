import Rule30.DoubleRelayBobbinTrackPostBugleStockDetector

/-! A common finite carrier opens directly onto the selected script.
The first high is a guard for all later high readings. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bugle.Stock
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
open Beacon (found)
open Flight (marker report)

def startTime (k : Nat) (s : List Bool) := 64360*k+138628*s.length+482
def clocks (k : Nat) (s : List Bool) := Selvedge.clocks (startTime k s)
def control (k : Nat) (s : List Bool) := prepare 0 k (script (clocks k s) s)
def Launch (x : Row) (k : Nat) (s : List Bool) (a b : Bool) :=
  Mask.Pin (Post.source x k) (control k s) a b

variable {x y : Row} {k t : Nat} {s : List Bool} {a b : Bool}

theorem deliver (g : Mask.Pin (Post.source x k) (prepare 0 k y) a b) (l : 0<k) :
    gate (run x (64360*k)) y (a && b) := by
  cases k with
  | zero => omega
  | succ k =>
    have h : Port (move 0 (Post.source x (k+1))) (prepare 0 k y) (a && b) := Mask.first g
    have z := ship (k:=k) (y:=y) h
    have e : trip 0 (move 0 (Post.source x (k+1))) k=view (run x (64360*(k+1))) 160 := by
      funext j
      rw [trip,move,Post.source,HiddenTile.Fir.view_run,HiddenTile.Fir.view_run,HiddenTile.Fir.view_run,←run_add,
        view,view,view,view,show Courier.period 0=64360 from rfl]
      congr 1;omega
      omega
    rwa [e] at z

theorem receipt (g : Launch x k s a b) (l : 0<k) :
    gate (run x (64360*k)) (script (clocks k s) s) (a && b) :=
  deliver g l

theorem guard (g : Launch x k s a b) (h : t+138146≤64360*k) : ¬marker x t := by
  let z : Row := fun (j : Int) => if j<160+↑k then Flight.control k (j-(160+↑k)) else x j
  have w (j : Int) (p : 0≤j) : Post.source z k j=Post.source x k j := by
    rw [Post.source,Post.source,view,view]
    exact if_neg (by omega)
  have q : Flight.Launch z k a b := by
    refine ⟨?_,(w _ (by decide)).trans g.one,(w _ (by decide)).trans g.two,
      (w _ (by decide)).trans g.tag,(w _ (by decide)).trans g.four,
      (w _ (by decide)).trans g.bit⟩
    intro j r
    rw [Post.source,view]
    unfold z
    rw [if_pos (by omega),show (160:Int)+↑k+j-(160+↑k)=j by omega]
  have eq (j : Int) (p : 160-↑(64360*k:Nat)≤j) : z j=x j := by
    unfold z
    split
    next u =>
      have m := g.left (j-(160+↑k)) (by omega)
      rw [Post.source,view,show (160:Int)+↑k+(j-(160+↑k))=j by omega] at m
      rw [m]
      exact Courier.stable 0 k k _ (by omega)
        (by rw [show Courier.period 0=64360 from rfl];omega)
        (by rw [show Courier.period 0=64360 from rfl];omega)
    rfl
  have e (i : Nat) (r : i≤t+64361) : run z i (-884)=run x i (-884) :=
    light_cone fun _ p _ => eq _ (by omega)
  have a := Flight.tooEarly q h
  rw [marker,e _ (by omega),e _ (by omega),e _ (by omega)] at a
  exact a

end Rule30.DoubleRelay.Bobbin.Track.Post.Bugle.Stock
