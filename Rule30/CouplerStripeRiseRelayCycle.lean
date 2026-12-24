import Rule30.CouplerStripeRiseRelayInput

/-! The moving strip containing the target, both inputs and
the clock returns to its initial state every four half-periods.
No claim of a least period is needed. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {m e : Nat} {i : Int} {x : Row} {u z : Bool}

theorem Setup.repeat (h : Setup m i e) (u : Bool) :
    Cycle (reference m e u) (i-1) (Rise.pulse m*2) := by
  intro j l
  rw [reference,←Switch.Register.add,Nat.add_comm]
  exact h.period.later _ j l

theorem Pins.back (p : Pins x i e u z) (h : Setup m i e) :
    Cycle x (i-1) (Rise.pulse m*2) := by
  intro j l
  have g := h.repeat u
  by_cases r : i≤j
  · rw [(p.share h).after _ j r,g j l,p.share h _ r]
  rw [show j=i-1 by omega,p.second]
  have f := p.transfer h (Rise.pulse m*2)
  rw [g _ (by omega),(h.ref u).2.2] at f
  exact (show ∀a b c : Bool,(a ^^ c)=(b ^^ c) → a=b by decide) _ _ _ f

theorem Pins.restore (p : Pins x i e u z) (h : Setup m i e) :
    Cycle x (i-2) (Rise.pulse m*4) := by
  rw [show Rise.pulse m*4=Rise.pulse m*2*2 by omega]
  apply Cycle.double
  rw [show i-2+1=i-1 by omega]
  exact p.back h

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Relay
