import Rule30.DoubleRelayBobbinTrackPostLimit

/-! Every possible terminal phase recurs. The permit in the
launch aperture agrees with the two earlier physical reads on
the final orbit. Neither read requires the selected bit. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Resume.Wheel
open TrackTriplet (init stream)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

variable {P w : Word} {H : Prop} (h : Latch.Emitter P w H)

def start (n : Nat) := (log h n).rank-20

theorem phase (n : Nat) : start h n+20=(log h n).rank ∧ (start h n+20)%40=n%40 := by
  have v := rank h n
  have e := (position P.length w.length n).2
  rw [←plan h] at e
  unfold start;omega

theorem hit (j k : Nat) :
    ∃m,start h (40*k+j+20)=j+40*m := by
  let n := 40*k+j+20
  have a := rank h n
  have b := phase h n
  refine ⟨(start h n-j)/40,?_⟩
  unfold n at *
  omega

theorem available (j cut : Nat) :
    ∃n≥cut,∃m,start h n=j+40*m :=
  ⟨40*cut+j+20,by omega,hit h j cut⟩

theorem soon (n : Nat) :
    tick (clock h) P w (start h n)<tick (clock h) P w (start h n+10) ∧
      tick (clock h) P w (start h n+10)<(log h n).date := by
  have q := (phase h n).1
  have a := (all h n).1
  rw [←a.1]
  exact ⟨(ordered _ h (by omega)).1,(ordered _ h (by omega)).1⟩

theorem enabled (n : Nat) :
    let d := log h n
    run (row h) d.date (d.site-2)=(bit (clock h) P w (start h n) &&
      bit (clock h) P w (start h n+10)) := by
  dsimp only
  have e := (all h n).2.2.1
  have f := (phase h n).1
  rw [e,prior,read _ h,read _ h,show (log h n).rank-20=start h n from rfl,
    show (log h n).rank-10=start h n+10 by omega]

theorem qualified (n : Nat) :
    (prior P w (log h n).rank && stream P w (log h n).rank)=true ↔
      Triple (Latch.initial P w) (start h n) := by
  have a := (phase h n).1
  rw [prior,←a,Nat.add_sub_cancel,show start h n+20-10=start h n+10 by omega,
    Bool.and_eq_true,Bool.and_eq_true,TrackTriplet.high,TrackTriplet.high,TrackTriplet.high,
    and_assoc]
  rfl

end Rule30.DoubleRelay.Bobbin.Track.Post.Resume.Wheel
