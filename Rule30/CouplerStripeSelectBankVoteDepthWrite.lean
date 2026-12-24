import Rule30.CouplerStripeSelectBankVoteDepthLogic

/-! At the same moving address as the old payload, the new
value is its XOR with the returned operand and the marker parity.
The answer never depends on a supplied date or depth. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Depth
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Switch.Register (right)
attribute [local irreducible] Switch.Register.right Carrier.ray

variable {x : Row} {p a : Bool} {k : Nat}

theorem enabled (h : Pins x p) (g : Gap x k a) (v : Stored x p k) :
    guard (bit (other x k) k) (bit p k) a (ray x k 4) (ray x k 5) := by
  by_cases l : k=2
  · obtain ⟨b,c⟩ := g.short l
    obtain ⟨d,e⟩ := v.early l
    rw [h.one] at c
    rw [d,e,b,l]
    rcases c with u|u
    · rw [u]
      exact Or.inl rfl
    rw [l] at u
    rw [u]
    cases p <;> unfold guard <;> decide
  left
  rw [←v.keep]
  exact v.late (by have := g.size;omega)

def result (x : Row) (p : Bool) (k : Nat) (a : Bool) := data x k ^^ p ^^ a

def interim (x : Row) (p : Bool) (k : Nat) :=
  bit (data x k) k ^^ (bit p k && !bit (other x k) k)

theorem outputs (h : Pins x p) (g : Gap x k a) :
    (a=true → ray x (k+2) 3=interim x p k) ∧ ray x (k+3) 5=result x p k a := by
  have f := keep h g g.size (Nat.le_refl _)
  obtain ⟨u,w⟩ := hit h g
  have m := readout x k _ _ _ _ _ _ (payload g) u w f.zero f.keep rfl rfl
  obtain ⟨r,s⟩ := logic (bit (data x k) k) _ _ _ _ _ (enabled h g f)
  rw [←m] at r s
  refine ⟨r,?_⟩
  dsimp only at s
  rw [s,result,bit,bit]
  exact (show ∀u p j a : Bool,((u ^^ j) ^^ (p ^^ j) ^^ a)=(u ^^ p ^^ a) by decide) _ _ _ _

theorem align (x : Row) (k : Nat) (m : Nat) :
    data (right x (k+m)) k=ray x (k+m) (2*↑m-1) := by
  rw [data,Switch.Register.west,show slot k+2*↑(k+m:Nat)=2*↑m-1 by unfold slot;omega]

theorem write (h : Pins x p) (g : Gap x k a) :
    (a=true → data (right x (k+2)) k=interim x p k) ∧
    data (right x (k+3)) k=result x p k a := by
  rw [align,align]
  exact outputs h g

end Rule30.WriteChain.Select.Bank.Vote.Depth
