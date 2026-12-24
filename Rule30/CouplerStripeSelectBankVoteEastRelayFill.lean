import Rule30.CouplerStripeSelectBankVoteEastRelayStable

/-! At any offset the output word is free. The initial
interval has the same length as the word. All earlier positions
on that transmission are undisturbed. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Relay
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required
open Bridge (Before)

def Supplied (x : Row) (j : Nat) (p : Point) (start n : Nat) (a : Nat → Bool) :=
  ∀i : Nat,i<n → Bridge.output x j p (start+i)=a i

variable {x y : Row} {n i : Nat} {p q : Point} {w : Span}

theorem position (p : Point) (i n : Nat) :
    Flow.site (place p i) n=place p (i+n) := by unfold place Flow.site;omega

theorem fill (x : Row) (j : Nat) (p : Point) (start n : Nat) (a : Nat → Bool) :
    ∃y,Flow.Patch y x (place p start) n ∧ Supplied y j p start n a := by
  induction n with
  | zero => exact ⟨x,fun _ _ => rfl,fun _ l => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨y,f,g⟩ := ih
    by_cases e : Bridge.output y j p (start+n)=a n
    · refine ⟨y,Flow.grow f,?_⟩
      intro k l
      by_cases b : k=n
      · rw [b,e]
      exact g k (by omega)
    refine ⟨Flow.change y (place p (start+n)),?_,?_⟩
    · rw [←position]
      exact Flow.switch f
    intro k l
    by_cases b : k=n
    · rw [b,Index.flip]
      exact (show ∀a b : Bool,a≠b → (!a)=b by decide) _ _ e
    exact ((Bridge.sameSchedule (Flow.eastern y (place p (start+n))) j).1
      (start+k) (by omega)).trans (g k (by omega))

theorem outside (f : Flow.Patch y x (edge w q) n) : Tail w q y x := Flow.outside f

theorem patch (f : Flow.Patch y x (place p i) n) : Patch x y p.slot (i+n) := by
  intro r l
  exact f _ (by unfold place Flow.site at *;omega)

end Rule30.WriteChain.Select.Bank.Vote.East.Relay
