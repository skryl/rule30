import Rule30.CouplerStripeQuartetCarryResult

/-! Aligned records at two different addresses give aligned
records everywhere to their west. Relative dates are measured
from each row's own load. -/
namespace Rule30.WriteChain.Quartet.Signal
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray)

def Echo (x y : Row) (s t : Nat) (k l : Int) (d : Nat) :=
  ∀i,d≤i → ray x (s+i) k=ray y (t+i) l

def Prefix (x y : Row) (s t : Nat) (k l : Int) (d : Nat) :=
  Echo x y s t k l d ∧ Echo x y s t (k-1) (l-1) d

variable {x y : Row} {s t d : Nat} {k l : Int}

theorem Prefix.symm (h : Prefix x y s t k l d) : Prefix y x t s l k d :=
  ⟨fun i a => (h.1 i a).symm,fun i a => (h.2 i a).symm⟩

theorem Prefix.advance (h : Prefix x y s t k l d) :
    Prefix x y s t (k-1) (l-1) d := by
  refine ⟨h.2,?_⟩
  intro i b
  have e := h.1 (i+1) (by omega)
  rw [←Nat.add_assoc,←Nat.add_assoc,Carrier.advance,Carrier.advance y,h.1 i b,h.2 i b,
    localRule,localRule] at e
  rw [show k-1-1=k-2 by omega,show l-1-1=l-2 by omega]
  exact (show ∀a b c : Bool,(a ^^ c)=(b ^^ c) → a=b by decide) _ _ _ e

theorem Prefix.west (h : Prefix x y s t k l d) (j : Int) (b : j≤k) :
    Echo x y s t j (l+(j-k)) d := by
  have p (n : Nat) : Prefix x y s t (k-↑n) (l-↑n) d := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [show k-↑(n+1:Nat)=k-↑n-1 by omega,show l-↑(n+1:Nat)=l-↑n-1 by omega]
      exact ih.advance
  have a := (p (k-j).toNat).1
  rw [show k-↑(k-j).toNat=j by omega,show l-↑(k-j).toNat=l+(j-k) by omega] at a
  exact a

end Rule30.WriteChain.Quartet.Signal
