import Rule30.CopperGuardPostResult

/-! Neither running the row for a finite time nor cutting the
western half-line at a different site makes the exterior periodic. -/
namespace Rule30.Copper.GuardPost
open TrackChime.Courier
open HiddenTile.Fir (view)
open HiddenTile.Birch (Exterior)
set_option maxRecDepth 8192
set_option Elab.async false
set_option maxHeartbeats 830000

open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin.Track.Post.Resume
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
variable {P w : Word} {H : Prop} (h : Latch.Emitter P w H)


theorem future (s a p : Nat) (l : 0<p) : ¬Exterior (run (row h) s) a p := by
  intro e
  obtain ⟨K,f⟩ := limited a p l
  let n := K+s+1
  have t : s≤(log h n).date := by
    have b := Post.Resume.length h (K+s)
    have v := (later h (K+s)).2.1
    unfold n;omega
  have u := far h n
  apply f _ e ((log h n).date-s) (log h n).hops (by unfold n at u;unfold n;omega)
  intro j g q
  rw [←run_add,Nat.add_sub_of_le t]
  exact retained h n j g q

theorem translated (s a p : Nat) (i : Int) (l : 0<p) :
    ¬Exterior (view (run (row h) s) i) a p := by
  intro e
  apply future h s (a+(-i).toNat) p l
  intro k
  have v := west e (-1-↑(a+(-i).toNat+k:Nat)-i) (by omega)
  rwa [view,view,
    show i+(-1-↑(a+(-i).toNat+k:Nat)-i-↑p)= -1-↑(a+(-i).toNat+k+p:Nat) by omega,
    show i+(-1-↑(a+(-i).toNat+k:Nat)-i)= -1-↑(a+(-i).toNat+k:Nat) by omega] at v

theorem different (u v : Nat) (i : Int) (l : 0<v) :
    ¬∀j≤i, run (row h) (u+v) j=run (row h) u j := by
  intro e
  have f : HiddenTile.Birch.Returns (view (row h) i) u v := by
    intro j g
    rw [HiddenTile.Fir.view_run,HiddenTile.Fir.view_run,view,view]
    exact e _ (by omega)
  obtain ⟨a,p,g,_,r⟩ := f.exterior l
  exact translated h 0 a p i g r

end Rule30.Copper.GuardPost
