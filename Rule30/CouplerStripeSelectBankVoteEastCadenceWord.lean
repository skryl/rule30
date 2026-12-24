import Rule30.CouplerStripeSelectBankVoteEastCadenceBlock

/-! Each of the earlier readings converts losslessly to
the common word at the last sender. Every prefix has an exact
inverse using the same external context and finite replay. -/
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

def Code (x y : Row) (j : Nat) (p q : Point) :=
  ∀d k : Nat,k<d →
    Relay.convert x j p q d (Relay.tailWord y j p q) k=Bridge.output y j q k ∧
    Relay.restore x j p q d (Bridge.output y j q) k=Relay.tailWord y j p q k

variable {x y : Row} {j s r m n d i : Nat} {p q : Point}

theorem code (h : Seed x j) (c : Clock x s) (a : Pick x s i p)
    (b : Pick x s m q) (l : i<m) (f : Patch x y q.slot d) : Code x y j p q := by
  have z := increasing h c a b l
  have e := Flow.outside f
  exact fun _ _ u => ⟨Relay.convertCorrect z e j u,Relay.restoreCorrect z e j u⟩

theorem consecutive (a : Read x y j s i n p q) (l : i<m) (b : Pick x s m q)
    {k : Nat} (e : k≤2*n+5) :
    Bridge.date y j p (Relay.gap p q+k)<q.tick ∧
    q.tick<Bridge.date y j q k := by
  obtain ⟨d,v⟩ := a.early k e
  have z := ordered s (show i+1≤m by omega)
  rw [←b.time] at z
  exact ⟨by omega,Bridge.later ..⟩

theorem converts (h : Seed x j) (c : Clock x s)
    (b : Pick x s m q) (v : Room s j r m n) (f : Patch x y q.slot d)
    (i : Nat) (u : r≤i) (l : i<m) :
    ∃p,Read x y j s i n p q ∧ Code x y j p q ∧
      ∀k : Nat,k≤2*n+5 → Bridge.date y j p (Relay.gap p q+k)<q.tick ∧
        q.tick<Bridge.date y j q k := by
  obtain ⟨p,a⟩ := sequence h c b v f i u (by omega)
  exact ⟨p,a,code h c a.same b l f,fun _ e => consecutive a l b e⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Cadence
