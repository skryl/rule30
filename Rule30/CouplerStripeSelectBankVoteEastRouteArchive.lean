import Rule30.CouplerStripeSelectBankVoteEastRouteHistory

/-! Earlier accepted launches, the consumed answers up to
and including each last pair, and their delivery dates are all
preserved by the later choices. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Route
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray
open Bridge (Point marker place pair localOr)

variable {x y : Row} {j n i : Nat} {p q r : Point}

def Archive (x y : Row) (j i : Nat) :=
  History x y j i ∧ ∀n : Nat,n<i → ∀p q,At x j n p → Next x j p q →
    Next y j p q ∧ Bridge.Before y x j p (pair p q+2) ∧
    ∀k : Nat,k≤pair p q+1 → Bridge.date y j p k=Bridge.date x j p k

theorem earlierBits (v : Pass x j p q) (u : Shared (Depth.slot q.slot+1) y x) :
    Bridge.Before y x j p (pair p q+2) ∧
    ∀k : Nat,k≤pair p q+1 → Bridge.date y j p k=Bridge.date x j p k := by
  have z : place p (pair p q+2)=Depth.slot q.slot := by
    rw [←(aligned v).2.2,Bridge.level,Bridge.level]
    omega
  rw [←z] at u
  obtain ⟨a,b⟩ := Bridge.sameSchedule u j
  exact ⟨a,fun k l => b k (by omega)⟩

theorem archive (h : Seed x j) (a : At x j i r) (u : Shared (Depth.slot r.slot+1) y x) :
    Archive x y j i := by
  refine ⟨history h a u,?_⟩
  intro n l p q f v
  obtain ⟨s,t,w⟩ := past a (show n+1≤i by omega)
  have e := same (At.step f v) t
  subst s
  have m : Shared (Depth.slot q.slot+1) y x := fun k z => u k (by unfold Depth.slot at *;omega)
  exact ⟨stableNext h (ready f) v m,earlierBits v.toPass m⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Route
