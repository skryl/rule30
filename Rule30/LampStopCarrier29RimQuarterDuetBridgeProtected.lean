import Rule30.LampStopCarrier29RimQuarterDuetBridgeOverlap

/-! A change at the old marker has no effect on the future train
decisions. The earlier proof of two changed arithmetic operations thus
concerns a distinct part of the same physical computation. -/
namespace Rule30.LampStop.Carrier29.Rim
open RingScan Carry
open Ruler (frame)
open ForwardLoom.Bobbin.Relay
open Rail Profile Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open TwentyThree.ArrayBit.Parallel
open Grid.Revisit.Visit
open Quad.Pulse.Beat.Toggle (trit Shows)
open Quad.Pulse.Beat.Toggle.Meet

set_option Elab.async false
set_option maxRecDepth 15000
set_option maxHeartbeats 110000000
set_option exponentiation.threshold 2048

namespace Adjust.Quarter.Duet.Bridge.Overlap

theorem spacing (i : Nat) (l : 0<i) : clockAt true invert i+58=30480*i := by
  cases i with
  | zero => contradiction
  | succ i =>
    rw [timeLaw,show elapsed true invert=30422 by rfl,show elapsed false invert=30480 by rfl]
    omega

theorem protectedTrain (n : Nat) (b : Bool) (j : Nat) (l : event n≤signTime j) :
    frame (toggle n b) (signTime j-event n) (location j)=pulse j := by
  let i := (event n+52)/30480
  let u := event n-6
  have h : 403185≤event n := by unfold event;omega
  have g : 2≤i := by unfold i;omega
  have r : i≤j := by unfold i;unfold signTime at l;omega
  have a : Distance.Fixed (frame (frame (start n b) 6) u) (toggle n b) 9729 := by
    rw [←Ruler.add,show 6+u=event n by unfold u;omega]
    intro k z
    rw [toggle,Sentry.flip,if_neg (by omega)]
  have f : clockAt true invert i≤u := by
    have e := spacing i (by omega)
    unfold u i at *
    omega
  have m : u≤clockAt true invert (i+1) := by
    have e := spacing (i+1) (by omega)
    unfold u i at *
    omega
  by_cases z : j=i
  · subst j
    have e : signTime i-event n≤6988 := by unfold signTime u i at *;omega
    rw [←a.cone _ _ (by unfold location;omega),←Ruler.add,←Ruler.add,
      show 6+(u+(signTime i-event n))=signTime i by unfold u;omega]
    exact decision _ _ _
  have w := Distance.synchronized (Witness.launched invert (word n b)) g f m a j (by omega)
  have d := (preserve (s:=stock invert) (a:=invert) w).2.1
  have p : phase true j=false := by cases j <;> first | rfl | omega
  have e := timetable j
  rw [p] at e
  rw [←Ruler.add,tendency,whereAt,show clockAt true invert j-u+moment false 0=
      signTime j-event n by
        have q := spacing j (by omega)
        have y := spacing (i+1) (by omega)
        unfold u at *
        omega] at d
  exact d

end Adjust.Quarter.Duet.Bridge.Overlap
end Rule30.LampStop.Carrier29.Rim
