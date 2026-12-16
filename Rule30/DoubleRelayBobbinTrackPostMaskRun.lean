import Rule30.DoubleRelayBobbinTrackPostMask

/-! The actual result of the two-input gate occupies the usual
westward Courier bit. Subsequent hops are unmodified. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Mask
open TrackChime
open TrackChime.Courier
open HiddenTile.Holly.Home.Sixteen (Ready)
open HiddenTile.Fir (view)
set_option Elab.async false

variable {x y : Row} {k : Nat} {u b : Bool}

theorem first (g : Pin x (load 0 y) u b) : Port (move 0 x) y (u && b) := by
  have h : Packet.Has x 0 2 2 := by
    intro j l
    rcases (show j=0 ∨ j=1 by omega) with rfl|rfl
    · exact g.one.symm
    exact g.two.symm
  have a := Gate.contact (y:=angled (TagRelay.Apex.Sequence.lay turns y)) g.left h
  rw [Gate.read,g.tag,g.four,g.bit] at a
  have e : TagRelay.Apex.Eye.logic u false b = (u && b) := by cases u <;> cases b <;> rfl
  rw [e] at a
  have z := TagRelay.Apex.Sequence.send (TrackChime.Courier.shift
    (y:=TagRelay.Apex.Sequence.lay turns y) a)
  have q : TagRelay.Apex.Sequence.eval turns (TagRelay.Apex.turn 2 (Gate.branch (u && b)))=
      label (u && b) := by cases u <;> cases b <;> decide +kernel
  have f : run (view (run (view (run x 482) (-160)) 18454) 159)
      (TagRelay.Apex.Sequence.size turns)=view (run x 64360) (-1) := by
    funext j
    rw [HiddenTile.Fir.view_run,HiddenTile.Fir.view_run,HiddenTile.Fir.view_run,
      ←run_add,←run_add,view,view,view]
    congr 1;omega
  rw [q,f] at z
  exact collect z

variable (g : Pin (Post.source x k) (control k) u b) (l : 0<k)
include g l

theorem receipt :
    Sink.Launch (run x (64360*k)) 0 (u && b) := by
  cases k with
  | zero => omega
  | succ k =>
    have h : Port (move 0 (Post.source x (k+1))) (control k) (u && b) := first g
    have e : move 0 (Post.source x (k+1))=Post.source (run x 64360) k := by
      funext j
      rw [move,Post.source,HiddenTile.Fir.view_run,Post.source,view,view,view,
        show TrackChime.Courier.period 0=64360 from rfl]
      congr 1;omega
    rw [e] at h
    rw [Nat.mul_succ,Nat.add_comm,run_add]
    exact Fast.receipt (n:=0) h

theorem crossed : run x (64360*k) 164=(u && b) := by
  have a := (window (receipt g l)).2.2.2.2
  rw [TrackChime.Courier.source,run,view] at a
  exact a

theorem station : TrackChime.Cycle.Active (run x (64360*k+482)) 17036 := by
  rw [run_add]
  have e := TrackChime.Cycle.active (Sink.landed (receipt g l))
  rw [show Sink.arrival 0=482 from rfl] at e
  exact e

theorem reported (j : Nat) :
    Fast.marker x (64360*k+482+j) ↔ (u && b)=true ∧ ∃m,j=36181+68144*m := by
  rw [Nat.add_assoc,Fast.marker,TagRelay.Apex.Beacon.shift]
  exact Sink.seen (receipt g l) false j

end Rule30.DoubleRelay.Bobbin.Track.Post.Mask
