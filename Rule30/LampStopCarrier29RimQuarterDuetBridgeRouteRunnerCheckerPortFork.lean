import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPortPeriod

/-! The early test drives the western jobs and the delayed high digit. -/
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
set_option maxRecDepth 7200
set_option maxHeartbeats 24000000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial.FourBit.Port

open LampStop.Quint

/-- The onset bit is also the leading difference on the complete eastbound
ray of the high digit. This is a diagnostic comparison only. -/
theorem onward (w : List Bool) (j : Nat) (p q : Bool) (r : Int) (y : Row)
    (t : Nat) (l : event w≤t) :
    Rightmost (run (opposite w j p q r y) (t-event w)) (run (host w j p q r y) t)
      (r+36+↑t-↑(event w)) := by
  have h : Rightmost (opposite w j p q r y) (run (host w j p q r y) (event w)) (r+36) := by
    constructor
    · simp [opposite,HiddenTile.Relay.put]
    intro i e
    rw [opposite,HiddenTile.Relay.put,if_neg (by omega)]
  have u := h.after (t-event w)
  rw [←run_add,Nat.add_sub_of_le l,show r+36+↑(t-event w:Nat)=r+36+↑t-↑(event w) by omega] at u
  exact u

theorem disagree {a b : Bool} (h : a≠b) : a=(!b) := by
  cases a <;> cases b <;> simp_all

/-- Positive path. The same single pin read by the western controller
is physically carried to the high cell of the later sum. Its separate
one-cell diagnostic complements exactly that digit. -/
theorem fork (w : List Bool) (j : Nat) (p q : Bool) (r : Int) (y : Row)
    (l : bit w j p q=true) :
    let a := p&&q
    let m := count w j
    let z := m+a.toNat
    let t := origin w+stamp m a
    let u := position w j a (r+36)
    let x := run (opposite w j p q r y) (t-event w)
    x (u+6)=low z ∧ x (u+5)=upper z ∧ x (u+3)=third z ∧ x u=(!low (z/8)) := by
  have h := output w j p q (r+36) (Pin.prepare y (r+36) Pin.route)
  have g := configured w j p q (r+36) (Pin.prepare y (r+36) Pin.route)
  dsimp only at h g ⊢
  rw [g.1] at h
  have e := pending w j p q l
  unfold ready at e
  have d := onward w j p q r y (origin w+stamp (count w j) (p&&q)) (by omega)
  rw [show r+36+↑(origin w+stamp (count w j) (p&&q):Nat)-↑(event w)=
    position w j (p&&q) (r+36) by unfold position shift mark;omega] at d
  refine ⟨(d.2 _ (by omega)).trans h.1,(d.2 _ (by omega)).trans h.2.1,
    (d.2 _ (by omega)).trans h.2.2.1,(disagree d.1).trans ?_⟩
  exact congrArg Bool.not h.2.2.2

end Dial.FourBit.Port
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
