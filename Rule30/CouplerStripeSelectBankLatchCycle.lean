import Rule30.CouplerStripeSelectBankLatchLocal

/-! Translation by a half-period keeps each local action
and complements the stored bit. -/
namespace Rule30.WriteChain.Select.Bank.Latch
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)
open Response (Live)
attribute [local irreducible] Carrier.ray

variable {x : Row} {s j p t : Nat}

theorem flips (h : Live x s j p) (l : s+p≤t) :
    state x j (t+p)=(!state x j t) := by
  rw [state,state,old h.active (by omega),old h.active (by omega),
    Response.aligned h l,h.active.flips _ (by omega),even _ h.multiple]
  exact (show ∀a b c : Bool,((!(!a) ^^ b) ^^ c)=(!((!a ^^ b) ^^ c)) by decide) _ _ _

theorem repeats (h : Live x s j p) (l : s+p≤t) :
    action x j (t+p)=action x j t := by
  have y : Relay.feed x (t+p) j=Relay.feed x t j := h.west _ (by omega) _ (by omega)
  rw [signal h.active (by omega),signal h.active (by omega),y,Response.aligned h l]

theorem again (h : Live x s j p) (l : s+p≤t) (k : Nat) :
    action x j (t+p*k)=action x j t := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ,←Nat.add_assoc,repeats h (by omega),ih]

theorem values (h : Live x s j p) (l : s+p≤t) (k : Nat) (r : Bool) :
    ∃i,(i=k ∨ i=k+1) ∧ state x j (t+p*i)=r ∧ action x j (t+p*i)=action x j t := by
  by_cases b : state x j (t+p*k)=r
  · exact ⟨k,Or.inl rfl,b,again h l k⟩
  refine ⟨k+1,Or.inr rfl,?_,again h l _⟩
  rw [Nat.mul_succ,←Nat.add_assoc,flips h (by omega)]
  exact (show ∀a b : Bool,a≠b → (!a)=b by decide) _ _ b

end Rule30.WriteChain.Select.Bank.Latch
