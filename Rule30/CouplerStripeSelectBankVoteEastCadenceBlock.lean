import Rule30.CouplerStripeSelectBankVoteEastCadenceFaithful
import Rule30.CouplerStripeSelectBankVoteEastCadenceDelay

/-! A whole word at one common set of moving sites is
read on a run of consecutive launches. All transfers through the
word and all its following timing decisions finish before the
next launch. -/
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

structure Read (x y : Row) (j s r n : Nat) (p q : Point) : Prop where
  same : Pick x s r p
  used : Pick y s r p
  enters : Link y p.tick p.slot p.side
  sends : Chain y j (Depth.slot p.slot) (Bridge.first p)
  sites : ∀k : Nat,place p (Relay.gap p q+k)=place q k
  early : ∀k : Nat,k≤2*n+5 →
    Bridge.date y j p (Relay.gap p q+k)<3*p.tick ∧ 3*p.tick<tick s (r+1)
  changed : ∀k : Nat,Response y j p q k
  words : ∀z,Shared (Depth.slot q.slot+1) z x → ∀d : Nat,
    (Relay.Same y z j p (Relay.gap p q) d ↔ Shared (place q d+1) y z) ∧
    (Timing y z j p q d ↔ Shared (place q d+1) y z)

variable {x y : Row} {j s r m n d : Nat} {p q : Point}

theorem read (h : Seed x j) (c : Clock x s) (a : Pick x s r p)
    (b : Pick x s m q) (l : r≤m) (v : Room s j r m n) (f : Patch x y q.slot d) :
    Read x y j s r n p q := by
  have u := Flow.outside f
  have e := order h c a b l
  have z := west e u
  refine ⟨a,retained a z,Route.origin h a.ready z,Route.chain h b.ready f p,
    position e,?_,response h b.ready u e,fun _ w => faithful h b.ready e u w⟩
  intro k g
  have p0 : Visit x p.tick p.slot p.side := a.ready
  have w := p0.tick.1
  exact ⟨budgeted h c a b l v y g,by rw [step,←a.time];omega⟩

theorem sequence (h : Seed x j) (c : Clock x s)
    (b : Pick x s m q) (v : Room s j r m n) (f : Patch x y q.slot d)
    (i : Nat) (u : r≤i) (l : i≤m) :
    ∃p,Read x y j s i n p q := by
  obtain ⟨p,a⟩ := choose h c i
  exact ⟨p,read h c a b l (room v u) f⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Cadence
