import Rule30.CouplerStripeSelectBankVoteEastStripResult

/-! Load any desired finite sequence of actual CNOT answers.
One initial bit is used at each address. Setting the next answer
does not disturb any previously packed answer. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Index
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required

def Works (x : Row) (j : Nat) (p : Point) (w : Nat → Bool) (n : Nat) :=
  ∀i : Nat,i<n → Bridge.output x j p i=w i

def pack (x : Row) (j : Nat) (p : Point) (w : Nat → Bool) : Nat → Row
  | 0 => x
  | n+1 =>
    let y := pack x j p w n
    if Bridge.output y j p n=w n then y else Flow.change y (place p n)

variable {x y : Row} {p : Point} {j n : Nat} {w : Nat → Bool}

theorem keep (g : Works x j p w n) (u : Shared (place p n+1) y x) :
    Works y j p w n := by
  intro i l
  exact ((Bridge.sameSchedule u j).1 i l).trans (g i l)

theorem flip (x : Row) (j : Nat) (p : Point) (n : Nat) :
    Bridge.output (Flow.change x (place p n)) j p n=(!Bridge.output x j p n) :=
  Flow.flipOutput (Flow.eastern _ _) (Flow.oppositeAt _ _) _ _

theorem compiled (x : Row) (j : Nat) (p : Point) (w : Nat → Bool) (n : Nat) :
    Patch x (pack x j p w n) p.slot n ∧ Works (pack x j p w n) j p w n := by
  induction n with
  | zero => exact ⟨original _ _,fun _ l => False.elim (by omega)⟩
  | succ n ih =>
    let y := pack x j p w n
    rw [pack]
    by_cases e : Bridge.output y j p n=w n
    · rw [if_pos e]
      refine ⟨Flow.grow ih.1,?_⟩
      intro i l
      by_cases z : i=n
      · rw [z];exact e
      exact ih.2 i (by omega)
    rw [if_neg e]
    refine ⟨Flow.switch ih.1,?_⟩
    intro i l
    by_cases z : i=n
    · rw [z,flip]
      exact (show ∀a b : Bool,a≠b → (!a)=b by decide) _ _ e
    exact keep ih.2 (Flow.eastern _ _) _ (by omega)

end Rule30.WriteChain.Select.Bank.Vote.East.Index
