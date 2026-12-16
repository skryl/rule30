import Rule30.DoubleRelayBobbinTrackPostBellLimit

/-! Read the launch permit and earlier producing command on the
same final orbit. Each contact is later than the preceding record.
Both input cells can be toggled independently at that contact. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Bell
open TrackTriplet (stream init)
open HiddenTile.Ivy.Fifo (Word)
open Resume (tick pin bit)
set_option Elab.async false

variable {P w : Word} {H : Prop} (h : Latch.Emitter P w H)

theorem head (n : Nat) :
    let d := stamp h n
    run (row h) d.date d.site=stream P w (rank (index P w n)) :=
  (delivered h n).launch

theorem prior (n j : Nat) (l : j<rank (index P w n)) :
    tick (clock h) P w j<(stamp h n).date ∧
      bit (clock h) P w j=stream P w j := by
  refine ⟨?_,Resume.read _ h j⟩
  have a := (Resume.ordered (clock h) h l).1
  rw [actual]
  dsimp only [order]
  exact Nat.lt_of_lt_of_le a (Nat.le_add_right ..)

theorem gate (n : Nat) :
    let d := stamp h n
    let i := rank (index P w n)
    let c := clock h
    tick c P w (i-20)<tick c P w (i-10) ∧ tick c P w (i-10)<d.date ∧
      run (row h) d.date (d.site-2)=(bit c P w (i-20) && bit c P w (i-10)) := by
  intro d i c
  have a : 20≤i := by have := (position (index P w n)).1;unfold i;omega
  have l : i-10<i := by omega
  refine ⟨(Resume.ordered _ h (by omega)).1,(prior h n (i-10) l).1,?_⟩
  rw [Resume.read _ h,Resume.read _ h]
  exact (delivered h n).permit

theorem generated (n : Nat) :
    let d := stamp h n
    let i := rank (index P w n)
    let c := clock h
    ∃j<i,Landing.written P w i j (run (row h) d.date d.site) ∧
      tick c P w j<d.date ∧ run (row h) (tick c P w j) (pin c P w j)=true := by
  intro d i c
  have a : (init w).length+20≤i := (room P w n).2.2
  obtain ⟨j,l,r⟩ := Landing.generated h (show (init w).length≤i by omega)
  have e : run (row h) d.date d.site=stream P w i := head h n
  rw [e]
  exact ⟨j,l,r,(prior h n j l).1,(prior h n j l).2.trans r.1⟩

theorem raw (n m : Nat) (l : m≤index P w n) :
    let d := stamp h n
    let x := row h
    let s := probe (index P w n) m
    let u := run x d.date (d.site-2)
    let b := run x d.date d.site
    run x s 15=(u && b) ∧ run x d.receipt 164=(u && b) ∧
    run (d.edit x d.site) (s-d.date) 15=(u && !b) ∧
    run (d.edit x (d.site-2)) (s-d.date) 15=(!u && b) := by
  dsimp only
  have a := delivered h n
  rw [a.permit,a.launch]
  exact ⟨a.heads m l,a.received,a.edited m l,a.disabled m l⟩

theorem future (n : Nat) : stop (index P w n)<(stamp h (n+1)).date := by
  have e : (stamp h (n+1)).site=
      (before h (n+1)).clock.tap (3*rank (index P w (n+1))+1)+↑(stamp h (n+1)).date :=
    shifted h _ _ rfl
  have v := Resume.depth (before h (n+1)).clock (3*rank (index P w (n+1))+1)
  rw [succ,show (before h (n+1)).clock.d=38 from rfl] at v
  rw [succ] at e
  have g := spacing (index P w n)
  have a : 164≤(stamp h (n+1)).site := by unfold Resume.Record.site Post.here;omega
  omega

end Rule30.DoubleRelay.Bobbin.Track.Post.Bell
