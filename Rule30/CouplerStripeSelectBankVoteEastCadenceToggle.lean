import Rule30.CouplerStripeSelectBankVoteEastCadenceExperiment

/-! Flip any one literal in the loaded block. At all n+1
readings the earlier launches and earlier answers are unchanged,
while that bit and its subsequent timing choice both reverse. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Cadence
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

variable {x y : Row} {j s r m n k d : Nat} {q : Point}

theorem flipped (f : Patch x y q.slot d) (l : k<d) : Patch x (alter y q k) q.slot d := by
  intro i e
  rw [alter,Flow.change,if_neg (by unfold place Flow.site;unfold Flow.site at e;omega)]
  exact f _ e

theorem repeated (h : Seed x j) (c : Clock x s) (a : Pick x s m q)
    (v : Room s j r m n) (f : Patch x y q.slot d) (l : k<d) :
    History x y s m ∧ History x (alter y q k) s m ∧
    ∀i : Nat,r≤i → i≤m → ∃p,
      Read x y j s i n p q ∧ Read x (alter y q k) j s i n p q ∧ Response y j p q k := by
  have b := flipped (q:=q) f l
  refine ⟨history h c a (Flow.outside f),history h c a (Flow.outside b),?_⟩
  intro i u e
  obtain ⟨p,g⟩ := choose h c i
  have t := room v u
  exact ⟨p,read h c g a e t f,read h c g a e t b,
    response h a.ready (Flow.outside f) (order h c g a e) k⟩

theorem delay {p : Point} (a : Read x y j s r n p q) (k : Nat) (u : k≤2*n+2) :
    Bridge.date y j p (Relay.gap p q+k+2)<tick s (r+1) := by
  have b := a.early (k+2) (by omega)
  rw [Nat.add_assoc]
  exact Nat.lt_trans b.1 b.2

end Rule30.WriteChain.Select.Bank.Vote.East.Cadence
