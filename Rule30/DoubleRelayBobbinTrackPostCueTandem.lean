import Rule30.DoubleRelayBobbinTrackPostCueSecond
import Rule30.DoubleRelayBobbinTrackPostCueDrift

/-! Couple a terminating flight and a continuing one. Their raw
sensor columns first differ at flight + 14520, then differ again
one tick later. The east can contain arbitrary material. -/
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

def fly (k : Nat) := 64360*k
def other (x : Row) (k : Nat) : Row := fun j =>
  if j<160+↑k then Courier.control 0 (j-(160+↑k)) else x j

structure Coupled (x y : Row) (k : Nat) (v : Bool) : Prop where
  finish : Sink.Launch (run x (fly k)) 0 v
  mobile : Rides y k v
  initial : Rightmost x y (-15404-↑(fly k))

variable {x y : Row} {u b v : Bool} {k : Nat}

theorem together (g : Mask.Pin (Post.source x k) (Mask.control k) u b) (l : 0<k) :
    Coupled x (other x k) k (u && b) := by
  refine ⟨Mask.receipt g l,?_,?_⟩
  · have same (j : Int) (p : 0≤j) :
        Post.source (other x k) k j=Post.source x k j := by
      rw [Post.source,view,other,if_neg (by omega),Post.source,view]
    refine ⟨u,b,rfl,?_,(same _ (by decide)).trans g.one,(same _ (by decide)).trans g.two,
      (same _ (by decide)).trans g.tag,(same _ (by decide)).trans g.four,
      (same _ (by decide)).trans g.bit⟩
    intro j p
    rw [Post.source,view,other,if_pos (by omega)]
    congr 1;omega
  have h (j : Int) (r : j<160+↑k) :
      x j=Seam.supply k (j-(160+↑k)) := by
    have z := g.left (j-(160+↑k)) (by omega)
    rw [Post.source,view,show (160:Int)+↑k+(j-(160+↑k))=j by omega] at z
    exact z
  constructor
  · have e : (-15404:Int)-↑(fly k)<160+↑k := by omega
    rw [other,if_pos e,h _ e,
      show (-15404:Int)-↑(fly k)-(160+↑k)=Seam.seam k+Seam.offset by
        rw [Seam.exactOffset];unfold Seam.seam fly;omega]
    exact Seam.track k
  intro i a
  rw [other]
  split
  next r =>
    rw [h _ r]
    apply Seam.inner _ _ (by omega)
    rw [Seam.point,Seam.exactOffset]
    unfold Seam.seam fly at *;omega
  rfl

theorem waited (h : Rides y k v) (l : 0<k) : waiting (run y (fly k)) v := by
  have a := (dispatch h).send k l
  have w : trip 0 (Post.source y k) k=view (run y (fly k)) 160 := by
    funext j
    rw [trip,Post.source,HiddenTile.Fir.view_run,view,view,view,
      show Courier.period 0=64360 by rfl,fly]
    congr 1;omega
  rwa [w] at a

theorem synchronized (h : Coupled x y k v) :
    FirstAt x y (-884) (fly k+14520) :=
  h.initial.firstAt (by omega)

theorem switches (h : Coupled x y k v) (l : 0<k) :
    run x (fly k+14521) (-884)≠run y (fly k+14521) (-884) := by
  rw [run_add,run_add]
  have f := h.initial.after (fly k)
  rw [Int.sub_add_cancel] at f
  exact second h.finish (waited h.mobile l) f

end Rule30.DoubleRelay.Bobbin.Track.Post.Cue
