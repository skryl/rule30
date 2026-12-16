import Rule30.DoubleRelayBobbinTrackPostMaskRun

/-! The western interior of a long zero-delay flight shifts left
by one cell every 64360 ticks. Four samples on column −884 obey
one Rule 30 equation even during the first, masked hop. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bell.Clash
open TrackChime.Courier
open HiddenTile.Fir (view)
set_option Elab.async false

def drift (x : Row) (t : Nat) :=
  run x (t+64360+1) (-884)=
    localRule (run x t (-884)) (run x (t+64360) (-884)) (run x (t+128720) (-884))

variable {x : Row} {k : Nat} {u b : Bool}

theorem moveAt (x : Row) (k : Nat) :
    move 0 (Post.source x (k+1))=Post.source (run x 64360) k := by
  funext j
  rw [move,Post.source,HiddenTile.Fir.view_run,Post.source,view,view,view,
    show TrackChime.Courier.period 0=64360 from rfl]
  congr 1;omega

theorem shift {t : Nat} (l : 19000≤k) (p : t≤17040)
    (g : ∀j<0,Post.source x (k+1) j=Mask.control (k+1) j)
    (f : ∀j<0,Post.source (run x 64360) k j=Mask.control k j)
    (a : Int) (q : -885≤a) (r : a≤ -884) :
    run x (t+64360) a=run x t (a+1) := by
  have z : run x t (a+1)=run (view x 1) t a := by
    rw [HiddenTile.Fir.view_run,view,Int.add_comm]
  rw [z,Nat.add_comm,run_add]
  apply light_cone
  intro j c d
  let i := j-(160+↑k:Int)
  have h : i<0 := by unfold i;omega
  have m := f i h
  have n := g i h
  rw [Post.source,view,show (160:Int)+↑k+i=j by unfold i;omega] at m
  rw [Post.source,view,show (160:Int)+↑(k+1:Nat)+i=1+j by unfold i;omega] at n
  rw [view,m,n]
  unfold Mask.control Fast.west
  apply stable _ _ _ _ h <;> rw [show TrackChime.Courier.period 0=64360 from rfl] <;>
    unfold i <;> omega

theorem drifts {t : Nat} (g : Mask.Pin (Post.source x k) (Mask.control k) u b)
    (l : 20002≤k) (p : t≤17040) : drift x t := by
  obtain ⟨j,rfl⟩ : ∃j,k=j+1+1 := ⟨k-2,by omega⟩
  have f : Port (move 0 (Post.source x (j+1+1))) (Mask.control (j+1)) (u && b) := Mask.first g
  rw [moveAt] at f
  have w : Port (move 0 (Post.source (run x 64360) (j+1))) (Mask.control j) (u && b) :=
    deliver (n:=0) f
  rw [moveAt] at w
  have a := shift (by omega) p g.left f.1 (-885) (by decide) (by decide)
  have z := shift (by omega) p f.1 w.1 (-884) (by decide) (by decide)
  rw [←run_add,←run_add,show 64360+(t+64360)=t+128720 by omega,Nat.add_comm 64360 t] at z
  rw [drift,run,Rule30.step]
  change localRule (run x (t+64360) (-885)) _ _=_
  rw [a,z]
  rfl

end Rule30.DoubleRelay.Bobbin.Track.Post.Bell.Clash
