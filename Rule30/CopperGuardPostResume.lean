import Rule30.CopperGuardPostBarrier

/-! The actual recovered-clock construction retains a growing
terminal support at every scheduled opening, including closed gates. -/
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


theorem masked (x : Row) (t k : Nat) (u : Bool) :
    Support (Post.Mask.row x t k u) t k :=
  fun j _ l => (Post.Mask.ready x t k u).left j l

theorem committed (a : Board P w) (i n : Nat) :
    Support (commit h a i n).board.x (commit h a i n).log.date
      (commit h a i n).log.hops :=
  masked a.x (a.order i 0).date (a.order i 0).hops (permit a.clock P w i)

theorem finiteSupport (n : Nat) :
    Support (part h n).x (log h n).date (log h n).hops := by
  cases n with
  | zero => exact committed h (Post.Resume.initial P w) (calendar P.length w.length 0) 0
  | succ n => exact committed h (part h n) (calendar P.length w.length (n+1)) (n+1)

theorem preserved (d : Record) {x y : Row} (f : ∀j≥d.west,x j=y j)
    (g : Support x d.date d.hops) : Support y d.date d.hops := by
  intro j l u
  refine (d.transfer f d.date _ ?_).symm.trans (g j l u)
  unfold Record.west Record.stop Record.landing Record.receipt Record.range
  omega

theorem retained (n : Nat) :
    Support (row h) (log h n).date (log h n).hops :=
  preserved (log h n) (fixed h n) (finiteSupport h n)

theorem far (n : Nat) :
    (log h n).date+n≤64360*(log h n).hops := by
  let c := clock h
  let d := log h n
  have e : c.d=38 := rfl
  have f : d.valid c P w := (all h n).1
  have l := (interval c h d.rank).1
  have g := gap_le c d.rank
  have b := depth c (3*d.rank+1)
  have r : n+20≤d.rank := by
    have a := rank h n
    unfold d;omega
  have p := f.2
  rw [pin,f.1,Clock.tap,Record.site,Post.here] at p
  rw [f.1] at l
  unfold gap at g
  unfold Clock.tap at b
  change d.date+n≤64360*d.hops
  omega

end Rule30.Copper.GuardPost
