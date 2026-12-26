import Rule30.SuccinctBalanceGate

/-! Several later outcomes are individual physical updates.
In particular the sum and carry of a half adder are adjacent
and the next update combines them. A second contact receives
the original operands beside a fixed bit and computes NOR. -/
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
set_option maxRecDepth 3500
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 8192

namespace Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
namespace Product.Balance.Quad
open Rearm (Machine West)
set_option maxHeartbeats 21000000
set_option maxRecDepth 6500

def advanceBit (a b : Bool) : Nat → Nat → Bool
  | 0,d => localBit a b d
  | t+1,d => localRule (advanceBit a b t (d+1)) (advanceBit a b t d) (advanceBit a b t (d-1))

variable {v : Plan} {w : List Bool} {b : Bool} {j m r : Nat}

theorem afterAt (h : wins (row v w b) j m r) (t d : Nat)
    (l : t≤d ∧ (d+t≤524 ∨ 1346+t≤d ∧ d+t≤2050)) :
    run (row v w b) (r+t) (atSite j d)=
      advanceBit (v (count w+j)).1 (v (count w+j)).2 t d := by
  induction t generalizing d with
  | zero => exact outputAt h (by unfold readable;omega)
  | succ t ih =>
    rw [←Nat.add_assoc,Rule30.run,Rule30.step,advanceBit,
      show atSite j d-1=atSite j (d+1) by unfold atSite;omega,
      show atSite j d+1=atSite j (d-1) by unfold atSite;omega,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)]

def contacts (g : Nat → Nat → Bool) (a b : Bool) :=
  g 0 368=false ∧ g 0 367=(a ^^ b) ∧ g 0 366=(a && b) ∧ g 1 367=(a || b) ∧
  g 1 1489=a ∧ g 1 1488=false ∧ g 1 1487=b ∧ g 2 1488=(a ^^ b) ∧
  g 2 1810=true ∧ g 2 1809=b ∧ g 2 1808=a ∧ g 3 1809=(!(a || b))

theorem truth (a b : Bool) : contacts (advanceBit a b) a b := by
  unfold contacts
  cases a <;> cases b <;> decide +kernel

theorem consume (h : wins (row v w b) j m r) :
    contacts (fun t d => run (row v w b) (r+t) (atSite j d))
      (v (count w+j)).1 (v (count w+j)).2 := by
  unfold contacts
  simp only [afterAt h 0 368 (by decide),afterAt h 0 367 (by decide),
    afterAt h 0 366 (by decide),afterAt h 1 367 (by decide),
    afterAt h 1 1489 (by decide),afterAt h 1 1488 (by decide),
    afterAt h 1 1487 (by decide),afterAt h 2 1488 (by decide),
    afterAt h 2 1810 (by decide),afterAt h 2 1809 (by decide),
    afterAt h 2 1808 (by decide),afterAt h 3 1809 (by decide)]
  exact truth _ _

end Product.Balance.Quad

end Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner
end Rule30.LampStop.Carrier29.Rim

namespace Rule30.Succinct.Charge.Double
open LampStop.Carrier29.Rim.Adjust.Quarter.Duet.Bridge.Rings.Pilot.Route.Runner.Product.Balance
set_option Elab.async false
set_option maxHeartbeats 4400000
attribute [local irreducible] Rule30.run

theorem clockFree (v u : Word) (a : List Bool) (b : Bool) (j m r : Nat)
    (h : Quad.wins (machine.explicit.row (encode v u a b)) j m r) :
    let x := machine.explicit.row (encode v u a b)
    let p := v.bit (value a+j)
    let q := u.bit (value a+j)
    (∀i : Fin 16,run x r (Quad.atSite j (Quad.tap i.val))=Quad.gate i.val p q) ∧
      Quad.contacts (fun t d => run x (r+t) (Quad.atSite j d)) p q := by
  rw [installed,board,exactRow] at h ⊢
  refine ⟨fun i => ?_,?_⟩
  · simpa only [pair,addressAt] using Quad.completeAt h i
  simpa only [pair,addressAt] using Quad.consume h

end Rule30.Succinct.Charge.Double
