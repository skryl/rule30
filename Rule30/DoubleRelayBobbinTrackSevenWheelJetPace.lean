import Rule30.DoubleRelayBobbinTrackSevenWheelJetSource

/-! Equalize arrival times without measuring the tap for the clock calculation. A pair of 391-pad hops has the exact same duration as a full Sprint. -/
namespace Rule30.TrackChime.Seven.Wheel.Jet
open TagRelay TagRelay.Apex
open HiddenTile
open HiddenTile.Holly.Home.Sixteen (Ready)
open HiddenTile.Fir (view)
open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin.Track.Latch
open DoubleRelay.Bobbin.Track.Latch.Duo
open ForwardLoom.B75
open Sprint (D Q hops)
open HiddenTile.Ivy.Fifo (Word)
set_option Elab.async false
set_option maxHeartbeats 2200000

def rounds (t : Nat) := (t+D-1)/D
def reach (t : Nat) := t+2097151+Q*rounds t
def turnAt (t : Nat) := reach t/1048576

theorem strict {t u : Nat} (l : t<u) : reach t<reach u := by
  unfold reach rounds D Q
  omega

theorem phaseAt (t : Nat) : reach t%7=t%7 := by unfold reach Q;omega

theorem whole {t : Nat} (e : t%1048576=1) : 1048576*turnAt t=reach t := by
  unfold turnAt reach Q;omega

structure Pace extends Plan where
  behind : pos≤↑time
  near : (time:Int)≤2*pos

namespace Pace
variable (s : Pace)

def pairs := (D*rounds s.time-s.d)/(D-2)
def runout := s.d-2*s.pairs

theorem fits :
    D*D≤s.runout ∧ s.runout+2*s.pairs=s.d ∧ hops s.runout+s.pairs=rounds s.time := by
  have := s.room
  have := s.behind
  have := s.near
  unfold Sprint.hops runout pairs Plan.d distance rounds D
  omega

theorem budget : Courier.period 391*(2*s.pairs)+flight s.runout=Q*rounds s.time+2110066 := by
  have := s.fits.2.2
  unfold Courier.period flight Q
  omega

def cable (y : Row) := Courier.prepare 391 (2*s.pairs) (path s.runout y)

variable {x y : Row} {b : Bool}
theorem pass (g : Courier.Port (Post.source x s.k) (s.cable y) b) :
    Courier.Port (Post.source (run x (Courier.period 391*(2*s.pairs))) (s.runout+908194))
      (path s.runout y) b := by
  have u := Courier.ship (n:=391) (k:=2*s.pairs) (y:=path s.runout y) g
  have f := s.fits.2.1
  have e : Courier.trip 391 (Post.source x s.k) (2*s.pairs)=
      Post.source (run x (Courier.period 391*(2*s.pairs))) (s.runout+908194) := by
    funext j
    rw [Courier.trip,Post.source,Fir.view_run,Post.source,Fir.view,Fir.view,Fir.view,Plan.k]
    apply congrArg
    omega
  rwa [e] at u

theorem dock (g : Courier.Port (Post.source x s.k) (s.cable y) b) :
    Ready (Harbor.port (run x (Q*rounds s.time+2110066))) y (Courier.label b) := by
  have h := Jet.dock s.fits.1 (s.pass g)
  rwa [←run_add,s.budget] at h

end Pace

end Rule30.TrackChime.Seven.Wheel.Jet
