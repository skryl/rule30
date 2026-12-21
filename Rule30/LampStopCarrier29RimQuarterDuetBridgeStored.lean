import Rule30.LampStopCarrier29RimQuarterDuetBridgeAddress
import Rule30.LampStopCarrier29RimQuarterDuetBridgeFlow

/-! A generated bit or the last value of a unary program writes
one chosen address. The bit stays in use. Its flip period is exactly
the requested clock delay, all lower addresses are undisturbed, and
the same orbit supports clocks of arbitrarily higher order. -/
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

namespace Adjust.Quarter.Duet.Bridge.Address
open Rearm (West)

variable {x : Row} {n i j s r : Nat} {b : Bool}

theorem live.tap (a : live x n i s b) (h : Rule30.Counter.ready i≤s) :
    Clock.Tap (view x n i) (2^i) (Rule30.Counter.tap i) := by
  have c := Rule30.Counter.clock i
  have l : s≤phase i s b := by
    unfold phase
    split
    · exact Nat.le_refl _
    exact Nat.le_add_right _ _
  refine ⟨c.pos,c.le,?_,?_,fun t _ => a.flips h t⟩
  · intro k e
    rw [a.lower h _ k e,a.lower h _ k e,←Nat.add_assoc]
    exact (c.prior.later (Nat.le_add_left _ _)) k e
  intro k e
  rw [a.read _ k e,a.read _ k e,←Nat.add_assoc]
  exact (c.cycle.later (Nat.le_add_left _ _)) k e

theorem live.higher (a : live x n i s b) (h : Rule30.Counter.ready i≤s) (l : i<j) :
    ∃k,Rule30.Counter.tap i<k ∧ Clock.Tap (view x n i) (2^j) k := by
  obtain ⟨k,u⟩ := a.grows (show 0<2^j from Nat.pow_pos (by decide))
  refine ⟨k,(a.tap h).before u ?_,u⟩
  rw [←Nat.mul_two,←Nat.pow_succ]
  exact Nat.pow_dvd_pow 2 l

theorem live.bit (a : live x n i s b) (t : Nat) :
    run x t (-↑n-↑t)=Rule30.Counter.read (phase i s b+t) (Rule30.Counter.tap i) := by
  have e := a.read t _ (Int.le_refl _)
  rw [←Rule30.Counter.read_eq] at e
  have f (u : Nat) (k : Int) :
      run (view x n i) u k=run x u (k-↑(n+Rule30.Counter.tap i:Nat)) := by
    induction u generalizing k with
    | zero => rfl
    | succ u ih =>
      rw [run,run,Rule30.step,Rule30.step,ih,ih,ih,
        show k-1-↑(n+Rule30.Counter.tap i:Nat)=k-↑(n+Rule30.Counter.tap i:Nat)-1 by omega,
        show k+1-↑(n+Rule30.Counter.tap i:Nat)=k-↑(n+Rule30.Counter.tap i:Nat)+1 by omega]
  rwa [Carrier.ray,f,show (↑(Rule30.Counter.tap i):Int)-↑t-↑(n+Rule30.Counter.tap i:Nat)=
    -↑n-↑t by omega] at e

theorem capture (h : Rule30.Counter.ready i≤s) (a : Tap.Working x n r b)
    (w : West (frame x 8) (n+11)=lowerTape i s) (stamp force : Bool) :
    live (Mediator.atHigh x n stamp force) (n+10) i s (decide (0<r) ^^ stamp ^^ force) :=
  write h ((Mediator.west a stamp force).trans w) (Mediator.signal a stamp force).1

theorem entered (h : Rule30.Counter.ready i≤s) (a : Tap.Working x n r b)
    (w : West (frame x 8) (n+11)=lowerTape i s) :
    live (frame x 8) (n+10) i s (decide (0<r)) := by
  have e := capture h a w false false
  rwa [Mediator.ordinary,Bool.xor_false,Bool.xor_false] at e

theorem controlled (h : Rule30.Counter.ready i≤s)
    (a : Line.Active x (n+1) b (lowerTape i s)) :
    live x n i s b := by
  have l : 0<(Line.signal b).length := by rw [(Line.leading b).1];decide
  have v := (a.token 0 l).trans ((Line.leading b).2 l)
  rw [Quad.Pulse.Beat.Toggle.trit,Ruler.origin,
    show 1-↑(n+1:Nat)=(-↑n:Int) by omega] at v
  apply write h a.west
  generalize x (2-↑(n+1:Nat))=p at v
  generalize x (-↑n)=q at v ⊢
  cases p <;> cases q <;> cases b <;> first | rfl | contradiction

end Adjust.Quarter.Duet.Bridge.Address
end Rule30.LampStop.Carrier29.Rim
