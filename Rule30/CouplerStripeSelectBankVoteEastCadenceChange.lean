import Rule30.CouplerStripeSelectBankVoteEastCadenceHistory

/-! At every earlier scan one literal data bit reverses
both the answer on its own line and the subsequent timing choice.
The earlier answers and transfer dates stay fixed. -/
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

variable {x y : Row} {j s r m n i : Nat} {p q : Point}

theorem position (l : p.slot≤q.slot) (i : Nat) :
    place p (Relay.gap p q+i)=place q i := by
  rw [Bridge.level,Bridge.level]
  unfold Relay.gap
  omega

def alter (y : Row) (q : Point) (i : Nat) := Flow.change y (place q i)

theorem preserved (u : Shared (Depth.slot q.slot+1) y x) (i : Nat) :
    Shared (Depth.slot q.slot+1) (alter y q i) x := by
  intro a v
  exact (Flow.eastern y (place q i) a (by unfold place Flow.site;omega)).trans (u a v)

structure Response (y : Row) (j : Nat) (p q : Point) (i : Nat) : Prop where
  earlier : Bridge.Before (alter y q i) y j p (Relay.gap p q+i)
  dates : ∀k : Nat,k≤Relay.gap p q+i+1 →
    Bridge.date (alter y q i) j p k=Bridge.date y j p k
  bit : Relay.tailWord (alter y q i) j p q i=(!Relay.tailWord y j p q i)
  decision : Relay.Immediate (alter y q i) j p (Relay.gap p q+i) ↔
    ¬Relay.Immediate y j p (Relay.gap p q+i)

theorem response (h : Seed x j) (b : Bridge.Ready x q)
    (u : Shared (Depth.slot q.slot+1) y x) (l : p.slot≤q.slot) (i : Nat) :
    Response y j p q i := by
  have m := h.size
  have a := Flow.inherits (beacon h) (Route.east b u) (by omega)
  have e := position l i
  unfold place at e
  have z := Flow.alternate a (by have := Flow.negative p.slot;omega :
    Depth.slot p.slot+1<(↑j:Int)) (Bridge.first p) (Relay.gap p q+i)
  rw [e] at z
  exact ⟨z.2.1,z.1,z.2.2.1,z.2.2.2⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Cadence
