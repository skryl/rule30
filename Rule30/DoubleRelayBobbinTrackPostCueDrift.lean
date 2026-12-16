import Rule30.DoubleRelayBobbinTrackPostCueHop

/-! The continuing courier obeys one raw equation on the sensor
at every ordinary tick. This remains true just as the last hop
goes past the sensor. There is no blank interval before the receipt. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Cue
open TrackChime
open TrackChime.Courier
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Holly.Home.Sixteen renaming Ready → Armed
open Routing.Op (LeftEq)

set_option Elab.async false
set_option maxHeartbeats 700000
set_option maxRecDepth 1800

def Rides (x : Row) (k : Nat) (v : Bool) := Fed (Post.source x k) v

def quiet (x : Row) (t : Nat) :=
  run x (t+64361) (-884)=localRule (run x t (-884))
    (run x (t+64360) (-884)) (run x (t+128720) (-884))

variable {x y : Row} {v : Bool} {t k m : Nat} {j : Int}

theorem travel (h : Rides x k v) (l : m≤k) :
    Rides (run x (64360*m)) (k-m) v := by
  by_cases u : m=0
  · rw [u,Nat.sub_zero]
    exact h
  have e := (dispatch h).send m (by omega)
  have a : trip 0 (Post.source x k) m=Post.source (run x (64360*m)) (k-m) := by
    funext j
    rw [trip,Post.source,HiddenTile.Fir.view_run,Post.source,view,view,view,
      show Courier.period 0=64360 by rfl]
    congr 1;omega
  rw [a] at e
  exact ordinary e

theorem shift (h : Rides x k v) (l : t+64360≤64360*k+64359) (r : j≤ -884) :
    run x (t+64360) j=run x t (j+1) := by
  let m := t/64360
  let d := t%64360
  have f : m<k := by unfold m;omega
  have a : t=64360*m+d := (Nat.div_add_mod ..).symm
  have b : t+64360=64360*(m+1)+d := by omega
  let i := j-(160+↑(k-(m+1)):Int)
  have z := hop (travel h (m:=m+1) f) (travel h (m:=m) (by omega))
    (t:=d) (by unfold d;omega) (j:=i) (by unfold i;omega)
  rw [Post.source,Post.source,HiddenTile.Fir.view_run,HiddenTile.Fir.view_run,view,view,
    ←run_add,←run_add,show (160:Int)+↑(k-(m+1))+i=j by unfold i;omega,
    show (160:Int)+↑(k-m)+i=j+1 by unfold i;omega,←a,←b] at z
  exact z

theorem uniform (h : Rides x k v) (l : t+128720≤64360*k+64359) :
    quiet x t := by
  have a := shift h (t:=t) (by omega) (j:= -885) (by decide)
  have b := shift h (t:=t+64360) (by omega) (j:= -884) (by decide)
  rw [show t+64360+64360=t+128720 by omega] at b
  rw [quiet,show t+64361=t+64360+1 by omega,run,Rule30.step]
  change localRule (run x (t+64360) (-885)) _ (run x (t+64360) (-884+1))=_
  rw [a,b,show (-885:Int)+1= -884 by decide]

end Rule30.DoubleRelay.Bobbin.Track.Post.Cue
