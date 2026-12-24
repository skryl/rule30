import Rule30.CouplerStripeSelectBankVoteEastBridgeEarliest

/-! Starting with the first match gives one unbounded
sequence. Each member is the source for its own next search. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Bridge
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

inductive At (x : Row) (j : Nat) : Nat → Point → Prop
  | start {p : Point} (a : Ready x p) (f : Scale x p.tick) : At x j 0 p
  | step {i n : Nat} {p q : Point} (u : At x j i p) (v : Next x j p q n) : At x j (i+1) q

variable {x : Row} {j n i : Nat} {p q r : Point}

theorem ready (u : At x j i p) : Ready x p := by
  cases u with
  | start a _ => exact a
  | step _ v => exact v.receiver

theorem visits (h : Seed x j) (i : Nat) : ∃p,At x j i p := by
  induction i with
  | zero =>
    obtain ⟨t,_,g⟩ := bounded h
    obtain ⟨p,rfl,y⟩ := existsPoint h g.clock
    exact ⟨p,.start y g⟩
  | succ i ih =>
    obtain ⟨p,u⟩ := ih
    obtain ⟨q,n,v⟩ := existsNext h (ready u)
    exact ⟨q,.step u v⟩

theorem uniqueAt (h : Seed x j) (u : At x j i p) (v : At x j i q) : p=q := by
  induction u generalizing q with
  | start a f =>
    cases v with
    | start b g =>
      exact samePoint h a b (Nat.le_antisymm (f.first _ g.clock) (g.first _ f.clock))
  | step _ c ih =>
    cases v with
    | step w d =>
      have e := ih w
      subst_vars
      exact (sameNext h c d).1

theorem grows (u : At x j i p) : 8+i≤p.slot ∧ i<p.tick := by
  induction u with
  | @start p a f =>
    change Visit x p.tick p.slot p.side at a
    exact ⟨a.size,f.clock.1⟩
  | step _ v ih =>
    have := advance v.toHit
    have := after v.toHit
    omega

theorem live (h : Seed x j) (i : Nat) :
    ∃p q n,At x j i p ∧ At x j (i+1) q ∧ Next x j p q n := by
  obtain ⟨p,u⟩ := visits h i
  obtain ⟨q,n,v⟩ := existsNext h (ready u)
  exact ⟨p,q,n,u,.step u v,v⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Bridge
