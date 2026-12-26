import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerMeter
import Rule30.LampStopCarrier29MeterShot

/-! The effective number of quiet pairs and initial
bit are both carried to the same handover. No digit or arrival date
is supplied to the western installation. -/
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
set_option maxRecDepth 3400
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial
open Meter (strip)
variable {x : Row} {s : RingScan.Tape} {n i k r m : Nat}

def laps (k : Nat) := 29*(k/2)+26*(low k).toNat
def prepared (s : RingScan.Tape) := Rearm.preload (wave 453) s

theorem split (k : Nat) : date k=453+2*laps k := by
  unfold date laps age low;omega

theorem track (e : Output x n k) (l : r≤laps k) :
    strip (frame x (453+2*r)) n=
      Arithmetic.iterate pairStep r (strip (frame x 453) n) := by
  induction r with
  | zero => simp [Arithmetic.iterate]
  | succ r ih =>
    have f := split k
    have a := e.quiet (453+2*r) (by omega)
    have b := e.quiet (453+2*r+1) (by omega)
    have c : trit (frame x (453+2*r)) n 0=Carrier29.clock (3+0) := by
      rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin]
      exact a.trans (by unfold turn;rw [if_neg (by omega)];rfl)
    have d : trit (frame x (453+2*r)) n 1=Carrier29.clock (3+1) := by
      rw [Quad.Pulse.Beat.Toggle.trit,←Ruler.add]
      exact b.trans (by unfold turn;rw [if_pos (by omega)];rfl)
    have p := Meter.step (a:=3) c
    have q := Meter.step (a:=3) d
    rw [Ruler.origin] at p
    rw [p,ih (by omega)] at q
    rw [show 453+2*(r+1)=453+2*r+2 by omega,Ruler.add]
    exact q

theorem atTime (l : 2≤n) (e : Output x n k) (g : West x n=prepared s) :
    strip (frame x (date k)) n=Arithmetic.iterate pairStep (laps k) s := by
  have u := Rearm.release l (e.drive (t:=0) (r:=453) (by decide)
    (by rw [split];omega)) (s:=s) (by rw [Ruler.origin];exact g)
  rw [Ruler.origin,show (wave 453).length=453 by simp [wave]] at u
  change strip (frame x 453) n=s at u
  rw [split,track e (Nat.le_refl _),u]

theorem read (l : 2≤n) (e : Output x n k) (g : West x n=prepared s)
    (u : Arithmetic.Agree (tap i+1) s Meter.seed) :
    meter.decode Meter.mask (strip (frame x (date k)) n) (i+1)=laps k%2^(i+1) := by
  apply meter.read Meter.honest
  intro j v
  have y : meter.tap j≤tap i := by
    rcases Nat.eq_or_lt_of_le (show j≤i by omega) with a|a
    · rw [a];exact Nat.le_refl _
    exact Nat.le_of_lt (meter.increasing a)
  rw [atTime l e g,Odometer.Clock.sample,atState]
  exact ((lawful.power _).preserve u) _ (by omega)
end Dial
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
