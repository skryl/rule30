import Rule30.LampStopCarrier29RimQuarterDuetBridgeRouteRunnerProbe

/-! The first live zero and its exact continuation.
The optional one-site flip is only a causal diagnostic. All execution
statements on the original orbit use the unedited row. -/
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
set_option maxRecDepth 8500
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product
open Rearm (Machine West)
variable {x : Row} {s : RingScan.Tape} {n k d : Nat} {p q : Bool} {u : List Op}

theorem startTap (h : Machine x n 0 (install u s)) (e : Bool) :
    Live (Tile.onward x n 0 e) (n+2075) 0 (!e) (Feedback.load u (Feedback.close s)) := by
  obtain ⟨_,v,_,w⟩ := Pilot.charges (b:=true) (s:=Feedback.load u (Feedback.close s)) h
  have f (e : Bool) : Pair.Signal (Tile.tap x n 0 e) (n+2075) 48 445 (some (!e)) := by
    have y := v e
    rw [Pilot.tested,←Ruler.add,Bool.true_xor] at y
    exact y
  refine ⟨by omega,⟨rfl,by omega,?_⟩,?_⟩
  · rw [Ruler.origin]
    exact (f e).active
  have a := Tile.sameAfter (Tile.untouched x n 0 e) (by omega) (p:=48)
    (f e).prior (f false).prior
  rw [Tile.onward,a,←Tile.onward,Tile.usual]
  exact w

theorem tapped (h : Machine x n 0 (install (direct p q) s)) (e : Bool) :
    Machine (frame (Tile.tap x n 0 e) 4371) (n+7333) ((!e && (p&&q)).toNat) s := by
  have y := Feedback.discharge (Feedback.pass (startTap h e))
  have c : cost (direct p q) (!e)=(!e && (p&&q)).toNat := by
    cases e <;> cases p <;> cases q <;> decide
  rw [Tile.onward,←Ruler.add,←Ruler.add,c,Nat.zero_add,
    Nat.add_assoc n,Nat.add_assoc n,
    show ticks (direct p q)=3782 by simp [direct,next,lead,ticks,Op.base],
    show rays (direct p q)=5059 by simp [direct,next,lead,rays,Op.span]] at y
  exact y

/-- The count difference caused by changing the gate alone is
still present at every later return, however far downstream. -/
theorem difference (h : Machine x n 0 (supply (direct true true) d)) (e : Bool) (j : Nat) :
    Machine (frame (Tile.tap x n 0 e) (4371+5390*j))
      (n+7333+7333*j) ((!e).toNat+j) (supply (direct true true) d) := by
  rw [returnInstall] at h
  have y := perpetual (tapped h e) j
  obtain ⟨a,b,c,_⟩ := schedule true true
  rw [←Ruler.add,a,b,c] at y
  simp only [Bool.and_true,Bool.toNat_true,Nat.one_mul] at y
  exact y

theorem gateReturn (h : Machine x n k (supply (direct p q) d)) :
    (∀i≤k,flag x n i=decide (i=k) ∧
      nand x n i=(flag x n i && !(p&&q)) ∧
      both x n i=(flag x n i && (p&&q))) ∧
    Machine (frame x 5390) (n+7333) (k+(both x n k).toNat) (supply (direct p q) d) := by
  rw [returnInstall] at h
  exact ⟨fun _ l => wires h l,returnBoth h⟩

end Product

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim
