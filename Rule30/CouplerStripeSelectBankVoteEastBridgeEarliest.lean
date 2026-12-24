import Rule30.CouplerStripeSelectBankVoteEastBridgeReach

/-! Follow the first clock whose marker is already
reached by the preceding chain. Determinism includes the index
of the handoff that supplies this marker. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Bridge
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray

structure Next (x : Row) (j : Nat) (p q : Point) (n : Nat) : Prop extends Hit x j p q n where
  earliest : ∀r i,Hit x j p r i → q.tick≤r.tick

variable {x : Row} {j n i : Nat} {p q r : Point}

theorem earlierHit (t : Nat) (y : ∃q n,Hit x j p q n ∧ q.tick=t) :
    ∃q n,Next x j p q n := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases a : ∃r i,Hit x j p r i ∧ r.tick<t
    · obtain ⟨r,i,b,l⟩ := a
      exact ih _ l ⟨r,i,b,rfl⟩
    obtain ⟨q,n,b,e⟩ := y
    exact ⟨q,n,b,fun r i c => e.symm ▸ Nat.le_of_not_gt (fun l => a ⟨r,i,c,l⟩)⟩

theorem existsNext (h : Seed x j) (a : Ready x p) : ∃q n,Next x j p q n := by
  obtain ⟨q,n,g⟩ := reaches h a
  exact earlierHit _ ⟨q,n,g,rfl⟩

theorem sameNext (h : Seed x j) (a : Next x j p q n) (b : Next x j p r i) :
    q=r ∧ n=i :=
  sameHit h a.toHit b.toHit (Nat.le_antisymm (a.earliest _ _ b.toHit) (b.earliest _ _ a.toHit))

end Rule30.WriteChain.Select.Bank.Vote.East.Bridge
