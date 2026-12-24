import Rule30.CouplerStripeSelectBankVoteEastRulerSuffixNextRead

/-! At a fixed selected rank the earlier readings
and all intermediate readings retain the complete remaining
word. Prefix agreement and each address sign are exact. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Suffix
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
open Block (Base Setup Phase Operation period atBlock Tracks)

structure Relay (x : Row) (j : Nat) (p : Point) (q : Nat → Point) (k : Nat)
    (f : Nat → Nat → Bool) : Prop where
  consumed : ∀u t,AtWord f (turn k t+u) (k+1) (f (turn k 0+u))
  suffix : ∀u,Counter (tail f k u)
  passes : ∀u,Tracks (tail f k u) (control x j q k) ∧ Tracks (control x j q k) (tail f k u)
  decision : ∀u t d z,Step x j p q k t d z → Disagrees (tail f k u) t d
  marker : ∀u t d z,Step x j p q k t d z → ∀i : Nat,i≤d →
    right x z.tick (Bridge.marker (q (lift k i)))=
      (tail f k u t i ^^ reference (tail f k u) i)

variable {x : Row} {j s e b : Nat} {p r : Point} {q : Nat → Point}

theorem relay (a : Levels x p q) (h : Seed x j) (k : Nat) {f : Nat → Nat → Bool}
    (c : Counter f) : Relay x j p q k f := by
  have g := (codes a h k).2
  have y (u t d : Nat) (z : Point) (w : Step x j p q k t d z) :=
    Block.same g.changes (tail_code c.changes k u).changes w.tested
  refine ⟨lower c.changes k,tail_code c.changes k,through c.changes g k,y,?_⟩
  intro u t d z w i l
  rw [w.copy _ l,w.tested.copy l,(y u t d z w).copy l]

theorem phase (a : Base x s e p q) (h : Seed x j) (w : Phase x s e b r) (k : Nat) :
    Relay x j p q k (Block.word x j p q r) ∧ Relay x j p q k (Block.waits x j p q r) :=
  ⟨relay a.toLevels h k (w.codes a h).answers,relay a.toLevels h k (w.codes a h).decisions⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Suffix
