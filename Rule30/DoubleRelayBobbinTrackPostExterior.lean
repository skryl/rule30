import Rule30.DoubleRelayBobbinTrackPostSender

/-! Each selected preparation has a periodic left exterior already
at time zero. The finite bound is for one row at a time. It does
not supply a common period independent of the input or rank. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post
open TrackChime.Courier
open HiddenTile.Birch (Exterior)
open Diagonal.Packets.Spatial
open Diagonal.Packets.Ground (right)
open HiddenTile.Fir (view)
set_option Elab.async false

def finite (z : Row) (m : Nat) := ∃a p,0<p ∧ a+p≤m+1+2^(2*m) ∧ Exterior z a p

theorem returning {z : Row} {u v d : Nat} (l : 0<v) (h : d≤1)
    (q : ∀j : Int,j<0 → run z (u+v) (j-↑d)=run z u j) : finite z (u+v) := by
  have e := determines (r:=z) (t:=u+v) (s:=u) (d:=v+d) (a:= -2-↑(u+v:Nat))
    (by omega) (by omega) (by
      intro j f
      rw [right,right,show j+↑(u+v:Nat)=j+↑(v+d:Nat)+↑u-↑d by omega]
      exact q _ (by omega))
  obtain ⟨a,p,hp,le,t⟩ := e.repeats
  refine ⟨u+v+1+a,p,hp,by omega,?_⟩
  intro k
  rw [show (-1:Int)-↑(u+v+1+a+k+p)= -1-↑(u+v+1+a+k:Nat)-↑p by omega]
  exact t _ (by omega)

variable (x : Row) (t k : Nat)

theorem infiniteFinite (n : Nat) :
    finite (mount x t k (control n)) (t+period n) := by
  apply returning (d:=1) (by unfold period;omega) (by decide)
  intro j l
  have a := (line x t k n 1).1.1 (j-(160+↑k)) (by omega)
  have b := (launched x t k (control n)).1 (j-(160+↑k)) (by omega)
  rw [Nat.mul_one,view,show (160:Int)+↑k-↑(1:Nat)+(j-(160+↑k))=j-↑(1:Nat) by omega] at a
  rw [source,view,show (160:Int)+↑k+(j-(160+↑k))=j by omega] at b
  exact a.trans b.symm

theorem sinkFinite :
    finite (mount x t k (prepare 391 k Sink.west)) (t+Sink.arrival k+17036) := by
  apply returning (d:=0) (by decide) (by decide)
  intro j l
  have h := Sink.landed (sink x t k)
  have e : TagRelay.Apex.Echo.Repeats Sink.program 1 := fun _ => rfl
  have g := (e.ready h).base j l
  rw [(Sink.clock false 1).1,Nat.mul_one] at g
  rw [Int.ofNat_zero,Int.sub_zero,run_add,run_add _ t]
  exact g.trans (h.base j l).symm

theorem trioFinite :
    finite (board x t k) (t+TrioStart.epoch k+1048576*70) := by
  apply returning (d:=0) (by decide) (by decide)
  intro j l
  have h := startTrio x t k
  have g := (TrioStart.visit h 70).base j l
  rw [TrackChime.Trio.periodic] at g
  rw [Int.ofNat_zero,Int.sub_zero,run_add,run_add _ t]
  exact g.trans ((TrioStart.landed h).base j l).symm

end Rule30.DoubleRelay.Bobbin.Track.Post
