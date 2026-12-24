import Rule30.CouplerStripeSelectBankVoteEastBridgeResult

/-! This passive selection checks a clock family after
each sender. Its candidate ticks depend only on the sender tick.
Both operands of the deciding pair must already be in hand. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Route
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray
open Bridge (Point marker place pair localOr)

def tick (p : Point) (d : Nat) := p.tick*4*(4*d+1)

def Timed (p q : Point) := ∃d,q.tick=tick p d

structure Pass (x : Row) (j : Nat) (p q : Point) : Prop where
  ready : Bridge.Ready x q
  timed : Timed p q
  grows : p.slot<q.slot
  reached : Bridge.date x j p (pair p q+1)<q.tick

structure Next (x : Row) (j : Nat) (p q : Point) : Prop extends Pass x j p q where
  first : ∀r,Pass x j p r → q.tick≤r.tick

inductive At (x : Row) (j : Nat) : Nat → Point → Prop
  | start {p : Point} (a : Bridge.Ready x p) (f : Scale x p.tick) : At x j 0 p
  | step {i : Nat} {p q : Point} (u : At x j i p) (v : Next x j p q) : At x j (i+1) q

variable {x y : Row} {j i : Nat} {p q r : Point}

theorem ready (u : At x j i p) : Bridge.Ready x p := by
  cases u with
  | start a _ => exact a
  | step _ v => exact v.ready

theorem grows (u : At x j i p) : 8+i≤p.slot := by
  induction u with
  | @start p a _ =>
    change Visit x p.tick p.slot p.side at a
    exact a.size
  | step _ v ih =>
    have := v.grows
    omega

theorem earlier (v : Pass x j p q) : p.tick<q.tick :=
  Nat.lt_trans (Bridge.later x j p _) v.reached

theorem aligned (v : Pass x j p q) :
    place p (pair p q)=Depth.slot (Bridge.stage q) ∧ Bridge.stage q+1=q.slot ∧
    place p (pair p q)-2=Depth.slot q.slot := by
  have := v.grows
  rw [Bridge.level]
  unfold Depth.slot pair Bridge.stage
  omega

end Rule30.WriteChain.Select.Bank.Vote.East.Route
