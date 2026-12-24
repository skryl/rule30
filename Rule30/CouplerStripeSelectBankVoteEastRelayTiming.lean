import Rule30.CouplerStripeSelectBankVoteEastRelayBit

/-! The retransmitted bit controls whether the succeeding
transfer starts immediately or waits. Its polarity depends only
on the strict eastern continuation. -/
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

def Immediate (x : Row) (j : Nat) (q : Point) (k : Nat) :=
  Flow.pause x j (Depth.slot q.slot) (Bridge.first q) (k+1)=0

def opens (x : Row) (j : Nat) (p q : Point) (k : Nat) :=
  sign x j p q k ^^ Flow.phase x j (Depth.slot q.slot) (Bridge.first q) k

def branch (x : Row) (j : Nat) (p q : Point) (k : Nat) (b : Bool) :=
  variant x j p (gap p q+k) b

variable {x y : Row} {j k : Nat} {p q : Point}

theorem trigger (l : p.slot<q.slot) (u : Shared (place q k+1) y x)
    (v : Chain y j (Depth.slot q.slot) (Bridge.first q)) :
    Immediate y j q k ↔ Bridge.output y j p (gap p q+k)=opens x j p q k := by
  have e : Immediate y j q k ↔ Bridge.output y j q k=
      Flow.phase y j (Depth.slot q.slot) (Bridge.first q) k := v.branch k
  rw [e,letter l u,Flow.equalPhase u _ _ _ (Int.le_refl _),opens]
  exact (show ∀a b c : Bool,(a ^^ b)=c ↔ a=(b ^^ c) by decide) _ _ _

theorem triggerNext (l : p.slot<q.slot) (u : Shared (place q k+1) y x)
    (v : Chain y j (Depth.slot q.slot) (Bridge.first q)) :
    let b := Bridge.output y j p (gap p q+k)
    Immediate y j q (k+1) ↔ Bridge.output y j p (gap p q+k+1)=
      opens (branch x j p q k b) j p q (k+1) :=
  trigger l (following l u j) v

theorem earlier (g : Shared (place q k+1) y x) (j : Nat) :
    Bridge.date y j q (k+1)=Bridge.date x j q (k+1) ∧
    Before y x j q k :=
  ⟨(Bridge.sameSchedule g j).2 _ (Nat.le_refl _),(Bridge.sameSchedule g j).1⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Relay
