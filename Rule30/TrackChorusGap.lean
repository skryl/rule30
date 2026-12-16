import Rule30.TrackChorusSupply

namespace Rule30.TrackChorus
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open TrackBeacon (Word clock)
set_option Elab.async false
set_option maxHeartbeats 400000
open TrackNeedle hiding State origin input
open TrackStripe (input edge depth origin raw Marker)
open TrackNative (delay rank)
open HiddenTile.Ivy.Fifo (line config)
open ForwardLoom.Spur (heads)
open TrackClock (gap accepts hit strobes reports)
open TrackStack (Cycle Aligned UnitState Boot tape)
open Queue (skip production)

variable {P : CTS.Program} {u : Word} {k : Nat}

theorem growth (P : CTS.Program) (u : Word) (k : Nat) :
    A P u k+2^(3*k)≤A P u (k+1) := by
  rw [A,A,line,line,sourceStep,Nat.mul_succ]
  exact TrackRay.growth ..

theorem ordered (P : CTS.Program) (u : Word) {i j : Nat} (g : i<j) :
    arrival P u i<arrival P u j := by
  induction j with
  | zero => omega
  | succ j ih =>
    have v := growth P u j
    have := Nat.two_pow_pos (3*j)
    have w : arrival P u j<arrival P u (j+1) := by unfold arrival;omega
    by_cases y : i=j
    · rw [y];exact w
    exact Nat.lt_trans (ih (by omega)) w

def move (P : CTS.Program) (u : Word) (k : Nat) :=
  skip (3*k) (heads P u k)+2^(limit (3*k) (line P u k))*body
    (production P (3*k) (heads P u k))

theorem advance (l : line P u k≠[]) :
    A P u (k+1)=A P u k+move P u k := by
  obtain ⟨b,v,r⟩ := List.exists_cons_of_ne_nil l
  rw [A,A,move,heads,ForwardLoom.Spur.Walker.symbols _ _ _ b v r,r,List.headD_cons,
    Queue.consLimit,Nat.mul_succ,Queue.added,←Queue.pop (3*k) b v]
  omega

theorem interval (l : line P u k≠[]) :
    gap (arrival P u) k=2*move P u k+7 := by
  rw [TrackClock.gap,arrival,arrival,advance l]
  omega

theorem same (l : line P u k≠[]) :
    accepts (gap (arrival P u) k) ↔ accepts (gap (strobes P u) k) := by
  rw [interval l,TrackClock.launchGap l,TrackClock.panelScale,TrackClock.wait]
  change accepts (2*move P u k+7) ↔ accepts (move P u k+21*2^(3*k))
  unfold TrackClock.accepts;omega

end Rule30.TrackChorus
