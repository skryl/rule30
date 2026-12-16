import Rule30.DoubleRelayBobbinTrackPostCueListen
import Rule30.DoubleRelayBobbinTrackPostResult

/-! The first broken equation and the replies occur on the
actual limit row. The same receiver works after either edit. -/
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
open Resume (Record Board)
open HiddenTile.Ivy.Fifo (Word)
open TrackTriplet (stream)

def Service (d : Record) (x : Row) (u b : Bool) :=
  Heard (run x d.date) d.hops d.copies (u && b) ∧
  Heard (d.edit x d.site) d.hops d.copies (u && !b) ∧
  Heard (d.edit x (d.site-2)) d.hops d.copies (!u && b)

variable {x y : Row} {d : Record} {u b : Bool}

theorem stable (h : Service d x u b) (l : 2≤d.hops)
    (e : ∀j≥d.west,x j=y j) : Service d y u b := by
  have z := ending l
  have r : d.date+start d.hops+128720+22148+68144*d.copies≤d.stop := by
    unfold Record.stop Record.range Record.landing Record.receipt
    unfold fly at z
    omega
  refine ⟨transport h.1 ?_,transport h.2.1 ?_,transport h.2.2 ?_⟩
  · intro j a
    rw [←run_add,←run_add]
    exact d.transfer e _ _ (by unfold Record.west;omega)
  all_goals
    intro j a
    exact d.transferEdit e _ _ _ (by unfold Record.west;omega)

variable {P w : Word} {H : Prop} (h : Latch.Emitter P w H)

theorem mounted (a : Board P w) (i n : Nat) :
    let o := Resume.commit h a i n
    2≤o.log.hops → Service o.log o.board.x (Resume.prior P w o.log.rank) (stream P w o.log.rank) := by
  let d := a.order i n
  let v := Resume.permit a.clock P w i
  have r := Mask.ready a.x d.date d.hops v
  have s := Mask.toggle a.x d.date d.hops v
  have q := Mask.invert a.x d.date d.hops v
  have e : run a.x d.date (here d.hops)=stream P w i := a.raw i n h
  rw [e] at r s q
  intro o l
  change Service d (a.output i) (Resume.prior P w i) (stream P w i)
  rw [←a.enabled i h]
  exact ⟨listen r l,listen s l,listen q l⟩

theorem batch (n : Nat) (l : 2≤(Resume.log h n).hops) :
    let d := Resume.log h n
    Service d (Resume.part h n).x (Resume.prior P w d.rank) (stream P w d.rank) := by
  cases n
  · exact mounted h _ _ _ l
  · exact mounted h _ _ _ l

theorem device (n : Nat) :
    let d := Resume.log h n
    Service d (Resume.row h) (Resume.prior P w d.rank) (stream P w d.rank) := by
  have s := Seam.growth h (Resume.clock h) _ rfl (Resume.all h n).1
  have u := Resume.rank h n
  have l : 2≤(Resume.log h n).hops := by omega
  exact stable (batch h n l) l (Resume.fixed h n)

theorem begin_anywhere (n e m : Nat) (p : e≤start (Resume.log h n).hops) (r : m≤n) :
    let d := Resume.log h n
    let z := run (Resume.row h) d.date
    answer z e m true ↔ run (Resume.row h) d.receipt 164=true := by
  intro d z
  rw [answer_iff (device h n).1 p (by rw [Resume.count];exact r),
    (Resume.all h n).2.2.2.1.1]

end Rule30.DoubleRelay.Bobbin.Track.Post.Cue
