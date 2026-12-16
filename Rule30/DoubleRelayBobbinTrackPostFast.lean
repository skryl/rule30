import Rule30.DoubleRelayBobbinTrackPostScript

/-! An arbitrary hop time suffices for a recurring fixed-site test.
Sixteen samples recognize each late occurrence. This variant does
not exclude earlier matches during preparation or flight. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Fast
open TrackChime.Courier
open HiddenTile.Fir (view)
set_option Elab.async false

def marker := TagRelay.Apex.Beacon.found false false
def west (n k : Nat) := prepare n k Sink.west
def row (x : Row) (t n k : Nat) := mount x t k (west n k)
def time (n k : Nat) := period n*k

variable {x : Row} {k n : Nat} {b : Bool} (g : Port (Post.source x k) (west n k) b)
include g

theorem receipt : Sink.Launch (run x (time n k)) 0 b := by
  have e := ship g
  have s : trip n (Post.source x k) k=TrackChime.Courier.source (run x (time n k)) 0 0 := by
    funext j
    rw [trip,Post.source,TrackChime.Courier.source,run,HiddenTile.Fir.view_run,view,view,view,time]
    congr 1;omega
  rw [s] at e
  exact e

theorem bit : run x (time n k) 164=b := by
  have r := (window (receipt g)).2.2.2.2
  rw [TrackChime.Courier.source,run,view] at r
  exact r

theorem reported (u : Nat) :
    marker x (time n k+482+u) ↔ b=true ∧ ∃j,u=36181+68144*j := by
  rw [Nat.add_assoc,marker,TagRelay.Apex.Beacon.shift]
  exact Sink.seen (receipt g) false u

theorem detected : repeats marker x ↔ b=true := by
  constructor
  · intro a
    obtain ⟨s,l,r⟩ := a (time n k+482)
    obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le l
    exact ((reported g _).mp r).1
  intro h c
  exact ⟨time n k+482+(36181+68144*c),by omega,(reported g _).mpr ⟨h,c,rfl⟩⟩

omit g in
theorem physical (z : Row) (t p l : Nat) :
    let y := row z t p l
    let edit := Quiet.Beam.veto y t (here l)
    let u := time p l
    let a := run z t (here l)
    run y (t+u) 164=a ∧ run edit u 164= !a ∧
    (repeats marker y ↔ a=true) ∧ (repeats marker edit ↔ a=false) ∧
    (∀j,marker y (t+u+482+j) ↔ a=true ∧ ∃m,j=36181+68144*m) := by
  dsimp only
  have r := launched z t l (west p l)
  have s := toggle z t l (west p l)
  rw [run_add,later (alarm:=marker) (z:=row z t p l) t (TagRelay.Apex.Beacon.shift false false _ t)]
  refine ⟨bit r,bit s,detected r,(detected s).trans (iff_of_eq (Bool.not_eq_true' _)),?_⟩
  intro j
  rw [Nat.add_assoc t,Nat.add_assoc t,marker,TagRelay.Apex.Beacon.shift]
  exact reported r j

end Rule30.DoubleRelay.Bobbin.Track.Post.Fast

namespace Rule30.DoubleRelay.Bobbin.Track.Post.Fast
open TrackChime.Courier
open TrackLanding (Slot site date)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false

theorem exterior (z : Row) (t p l : Nat) :
    finite (row z t p l) (t+time p l+482+17036) := by
  apply returning (d:=0) (by decide) (by decide)
  intro j a
  have h := Sink.landed (receipt (launched z t l (west p l)))
  have e : TagRelay.Apex.Echo.Repeats Sink.program 1 := fun _ => rfl
  have g := (e.ready h).base j a
  rw [(Sink.clock false 1).1,Nat.mul_one] at g
  rw [Int.ofNat_zero,Int.sub_zero,run_add,run_add _ (t+time p l),run_add _ t]
  exact g.trans (h.base j a).symm

theorem selected {P w : Word} {H : Prop} (h : Latch.Emitter P w H) (i : Nat) (a : Slot) :
    let t := date P w i a
    let k := Landing.hops P w i a
    let x := row (TrackUniform.row P w) t 0 k
    let edit := Quiet.Beam.veto x t (site P w i a)
    let b := TrackTriplet.stream P w i
    run x (t+64360*k) 164=b ∧ run edit (64360*k) 164= !b ∧
    (repeats marker x ↔ b=true) ∧ (repeats marker edit ↔ b=false) ∧
    (∀j,marker x (t+64360*k+482+j) ↔ b=true ∧ ∃m,j=36181+68144*m) := by
  have e := physical (TrackUniform.row P w) (date P w i a) 0 (Landing.hops P w i a)
  dsimp only at e
  rw [Landing.raw i a h,Landing.placed i a h] at e
  exact e

end Rule30.DoubleRelay.Bobbin.Track.Post.Fast
