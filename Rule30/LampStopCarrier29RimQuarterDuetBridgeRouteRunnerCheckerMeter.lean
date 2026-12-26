import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerDetect

/-! Each pair of alternating ticks advances a western
odometer. The active pulse can carry either command on the
same aperture. The high digit can be arbitrarily distant. -/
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
open Arithmetic (Transform Unitriangular)
open Meter (honest)

def pairStep : Transform := fun v => Arithmetic.act (Meter.drive 4) (Arithmetic.act (Meter.drive 3) v)
def masked : Transform := fun v => Meter.mask (pairStep (Meter.mask v))
def state (k : Nat) := Arithmetic.iterate pairStep k Meter.seed

theorem lawful : Unitriangular pairStep :=
  (Arithmetic.control _).comp (Arithmetic.control _)

theorem unmask (k : Nat) : Arithmetic.iterate masked k Odometer.blank=Meter.mask (state k) := by
  induction k with
  | zero =>
    funext i
    change false=(Meter.seed i ^^ Meter.seed i)
    simp
  | succ k ih =>
    change masked (Arithmetic.iterate masked k Odometer.blank)=_
    rw [ih,masked,Meter.invert]
    rfl

theorem front (k : Nat) : Accumulator.Front (state k) (4*k) := by
  induction k with
  | zero => exact Meter.moving 0
  | succ k ih =>
    rw [show 4*(k+1)=4*k+2+2 by omega]
    exact (ih.next (Meter.drive 3)).next (Meter.drive 4)

def meter : Odometer.Clock where
  step := masked
  lawful := (honest.comp lawful).comp honest
  bound := fun i => 4*2^i
  live := by
    intro i
    have h := Nat.two_pow_pos i
    rw [unmask,Meter.mask,(front (2^i)).1,Meter.seed,decide_eq_false (by omega)]
    rfl

def tap (i : Nat) := meter.tap i

theorem extent (i : Nat) : i≤tap i ∧ tap i≤4*2^i := by
  refine ⟨?_,meter.bounded i⟩
  unfold tap
  induction i with
  | zero => omega
  | succ i ih => have := meter.grows i;omega

theorem atState (k : Nat) : Meter.mask (meter.state k)=state k := by
  change Meter.mask (Arithmetic.iterate masked k Odometer.blank)=_
  rw [unmask,Meter.invert]

theorem raw (i k : Nat) :
    Arithmetic.Agree (tap i) (state (2^i*k)) Meter.seed ∧
    state (2^i*k) (tap i)=(Meter.seed (tap i) ^^ low k) := by
  induction k with
  | zero => simp [Arithmetic.Agree,state,Arithmetic.iterate,low]
  | succ k ih =>
    have a := meter.same honest (2^i*k) i
    have b := meter.flip honest (2^i*k) i
    rw [Odometer.Clock.sample,Odometer.Clock.sample,atState,atState] at b
    rw [atState,atState] at a
    simp only [tap] at ih ⊢
    rw [Nat.mul_succ,b,ih.2]
    refine ⟨fun j l => (a j l).trans (ih.1 j l),?_⟩
    have h : low (k+1)=(!low k) := by
      by_cases g : k%2=1
      · simp [low,g,show (k+1)%2≠1 by omega]
      simp [low,g,show (k+1)%2=1 by omega]
    rw [h]
    cases Meter.seed (meter.tap i) <;> simp
end Dial
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
