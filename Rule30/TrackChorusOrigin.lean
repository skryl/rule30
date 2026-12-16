import Rule30.TrackChorusLatch
import Rule30.TrackPrismResult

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

theorem polarity (u : Word) (j : Nat) (v : Word) :
    TrackToggle.visits u (TrackToggle.stop u (launch j v)) (launch j v-1)=
      TrackPrism.bit v := by
  have r := Queue.twice v
  rw [TrackToggle.stop,rank (indexed j v),Queue.formula,
    ←show 2*(body v/2)+1=body v+1 by omega,TrackToggle.visit]
  cases v with
  | nil => rfl
  | cons b v =>
    cases b <;> simp only [Queue.body,Bool.toNat_true,Bool.toNat_false,TrackPrism.bit]
    · exact decide_eq_false (by omega)
    exact decide_eq_true (by omega)

variable {P : CTS.Program} {u : Word} {k : Nat} (h : u≠[])

/- The selected Toggle message appears at the first low on this
very sweep. Count every hop to the outlet, the stack and lab zero. -/
include h in
theorem contact (p : Prior P u k) :
    let a := A P u k
    let d := depth u (3*k)
    let m := delay d
    let x := origin u a-↑m
    let b := raw u (a+2^(3*k)) (depth u (3*k+1))
    TrackStripe.EndAt u a d ∧ edge u≤x ∧
      (TrackToggle.node u (a+m+1) x).core.aux.left=.send b ∧
      arrival P u k=a+m+1+(x-edge u).toNat+k+6*(body u+k) ∧
      atZero P u (arrival P u k)=true := by
  dsimp only
  let a := A P u k
  let m := delay (depth u (3*k))
  have w : 0<a := (Queue.range ..).1
  have v : level a=3*k := rank (indexed ..)
  have x := TrackStripe.scan h _ w
  have z := TrackStripe.cutoff u _ w
  rw [v] at x z
  have e := TrackStripe.distance u _ _ z
  refine ⟨x,e.1,?_,?_,(hear h _).mpr ⟨_,p,rfl⟩⟩
  · have g := (TrackToggle.all h (a-1) m).2
    have y : TrackToggle.stop u a≤2*m := by rw [TrackToggle.stop,v];unfold m delay;omega
    rw [TrackToggle.output,TrackToggle.reply,Nat.sub_add_cancel w,if_pos y] at g
    rw [TrackToggle.node,TrackToggle.core,TrackToggle.delayed]
    have l : TrackToggle.visits u (TrackToggle.stop u a) (a-1)=
        raw u (a+2^(3*k)) (depth u (3*k+1)) := by
      unfold a A;rw [polarity,TrackPrism.direct]
    rw [l] at g;exact g
  · have := e.2;unfold arrival a at *;omega

end Rule30.TrackChorus
