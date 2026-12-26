import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerCheckerPortParallel

/-! Common-date operation and the later programmed result on the same
finite board. Raw interventions furnish a separate causal check. -/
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
set_option maxHeartbeats 1200000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Checker
open Rearm (West Machine)
namespace Dial.FourBit.Port.Offset

attribute [local irreducible] Rule30.run Ruler.frame

def Position (d : Nat) (w : List Bool) (j : Nat) :=
  (↑(startAt d w j):Int)-↑(ray d)

def Moves (y : Row) (u : Int) (m : Nat) (c : Bool) :=
  run y 4 (u+10)=low (m+c.toNat) ∧ run y 4 (u+9)=(!upper (m+c.toNat)) ∧
  run y 6 (u+9)=toggle m c ∧ run y 6 (u+7)=carry m c

def Original (y : Row) (u : Int) (m : Nat) (a : Bool) :=
  y (u+12)=a ∧ y (u+6)=low m ∧ y (u+5)=upper m ∧ y (u+3)=third m ∧ y u=low (m/8)

theorem Used {y : Row} {n m t : Nat} {c : Bool}
    (h : Uses (Sensor.translate y t) n m c) : Moves y (↑t-↑(n+12:Nat)) m c := by
  simp only [Uses,Ruler.frame,Sensor.move] at h
  unfold Moves
  refine ⟨Eq.trans ?_ h.1,Eq.trans ?_ h.2.1,Eq.trans ?_ h.2.2.1,Eq.trans ?_ h.2.2.2⟩ <;>
    congr 1 <;> omega

/-- At a date independent of both operands, all four original bits and
the physical AND are visible. The next operation adds the AND to the low
two digits. A later read depends on whether all three low bits were set. -/
theorem readModify (d : Nat) (w : List Bool) (j : Nat) (p q : Bool) :
    let x := board d w j p q
    let a := command w j x
    let m := count w j
    let y := run x (startAt d w j)
    let u := Position d w j
    a=(p&&q) ∧ Original y u m a ∧ Moves y u m a ∧
    Register (run x (tick d w j a)) (site d w j a) (sum d m a) a := by
  have h := simultaneous d w j p q
  have g := h.digits
  have b := h.input
  have k := arithmetic d w j p q
  refine ⟨k.1,?_,Used (t:=startAt d w j) (n:=width d)
    (y:=run (board d w j p q) (startAt d w j)) ?_,k.2.2⟩
  · simp only [Original,Position,ray]
    rw [Ruler.frame] at b
    simp only [Ruler.frame] at g
    refine ⟨Eq.trans ?_ b,Eq.trans ?_ g.1,Eq.trans ?_ g.2.1,
      Eq.trans ?_ g.2.2.1,Eq.trans ?_ g.2.2.2⟩ <;> congr 1 <;> omega
  have f := h.live
  unfold Ruler.frame at f
  exact f

/-- A diagnostic intervention uses a single raw site in the actual row.
It cannot modify the other twelve cells of the register. -/
theorem rawCommand (d : Nat) (w : List Bool) (j : Nat) (p q c : Bool) :
    let x := board d w j p q
    let y := run x (startAt d w j)
    let u := Position d w j
    Moves (HiddenTile.Relay.put y (u+12) c) u (count w j) c := by
  let x := board d w j p q
  let t := startAt d w j
  let y := run x t
  let u := Position d w j
  have e : Sensor.translate (HiddenTile.Relay.put y (u+12) c) ↑t=set (frame x t) (width d) c := by
    funext i
    rw [Sensor.translate,HiddenTile.Relay.put,set,HiddenTile.Relay.put,Ruler.frame]
    by_cases h : i= -↑(width d)
    · rw [if_pos (by unfold t u Position ray;omega),if_pos h]
    rw [if_neg (by unfold t u Position ray;omega),if_neg h]
  apply Used (n:=width d) (t:=startAt d w j)
  rw [e]
  exact (simultaneous d w j p q).force c

theorem carryChanges (m : Nat) (a : Bool) :
    (toggle m (!a)≠toggle m a ↔ low m=true) ∧
    (carry m (!a)≠carry m a ↔ m%8=7) := by
  cases a <;> cases h : third m <;> simp [toggle,carry,h,upper,low]
    <;> unfold third low at h <;> omega

end Dial.FourBit.Port.Offset
end Product.Checker

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
