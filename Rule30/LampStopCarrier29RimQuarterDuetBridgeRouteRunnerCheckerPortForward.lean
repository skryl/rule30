import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPortMemory

/-! The first increment is itself an effective input to the delayed sum. -/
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
set_option maxHeartbeats 1100000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial.FourBit.Port.Offset

attribute [local irreducible] Rule30.run
open HiddenTile.Relay (put)
private theorem relay {y : Row} {u : Int}
    (h : run y 632 (u+638)=run y 4 (u+10)) (b : Bool) :
    run (put (run y 4) (u+10) b) 628 (u+638)=b := by
  rw [show 632=4+628 by rfl,run_add] at h
  by_cases l : b=run y 4 (u+10)
  · have e : put (run y 4) (u+10) b=run y 4 := by
      funext i
      rw [put]
      split
      · subst i;exact l
      rfl
    rw [e,h,l]
  have e : Rightmost (put (run y 4) (u+10) b) (run y 4) (u+10) := by
    constructor
    · simp [put,l]
    intro i g
    rw [put,if_neg (by omega)]
  have r := (e.after 628).1
  rw [show u+10+↑(628:Nat)=u+638 by omega,h] at r
  exact (disagree r).trans (disagree l).symm

/-- For either value of the early command, overriding the first
increment's low bit is sufficient to set the later low bit, preserving
the whole rest of the orbit up to the second diagnostic intervention. -/
theorem forwarded (w : List Bool) (j : Nat) (c b : Bool) :
    let x := board 1 w j true true
    let y := run x (startAt 1 w j)
    let u := Position 1 w j
    let z := put y (u+12) c
    run z 4 (u+10)=low (count w j+c.toNat) ∧
    run z 632 (u+638)=run z 4 (u+10) ∧
    run (put (run z 4) (u+10) b) 628 (u+638)=b := by
  let x := board 1 w j true true
  let y := run x (startAt 1 w j)
  let u := Position 1 w j
  have h := remembered w j
  cases c
  · have e := h.2.2.2.2.trans h.2.2.2.1.symm
    exact ⟨h.2.2.2.1,e,relay e b⟩
  have d : put y (u+12) true=y := by
    funext i
    rw [put]
    split
    · subst i;exact h.1.symm
    rfl
  dsimp only
  rw [d]
  have e := h.2.2.1.trans h.2.1.symm
  exact ⟨h.2.1,e,relay e b⟩

end Dial.FourBit.Port.Offset
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
