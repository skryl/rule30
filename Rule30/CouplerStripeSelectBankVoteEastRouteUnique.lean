import Rule30.CouplerStripeSelectBankVoteEastRouteChart

/-! Uniqueness of the first accepted launch also holds
for finite changes to the western data. Only gap geometry and
the first acceptance test are used. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Route
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right Carrier.ray
open Bridge (Point marker place pair localOr)

variable {x : Row} {j i : Nat} {p q r : Point}

theorem markOrder (u : Bridge.Ready x p) (v : Bridge.Ready x q) (e : p.tick=q.tick) :
    marker q≤marker p := by
  change Visit x p.tick p.slot p.side at u
  change Visit x q.tick q.slot q.side at v
  have l : marker q<0 := by have := Bridge.atMarker q;have := v.size;omega
  by_cases b : marker p<marker q
  · have s := u.gap.clear _ b l
    have g : right x q.tick (marker q)=true := v.gap.mark
    rw [e,g] at s
    contradiction
  omega

theorem fixed (u : Bridge.Ready x p) (v : Bridge.Ready x q) (e : p.tick=q.tick) : p=q := by
  have z := Int.le_antisymm (markOrder u v e) (markOrder v u e.symm)
  rcases p with ⟨s,k,a⟩
  rcases q with ⟨t,r,b⟩
  change s=t at e
  subst t
  change Depth.spot r b=Depth.spot k a at z
  cases a <;> cases b <;> simp [Depth.spot] at z ⊢ <;> omega

theorem sameNext (a : Next x j p q) (b : Next x j p r) : q=r :=
  fixed a.ready b.ready (Nat.le_antisymm (a.first _ b.toPass) (b.first _ a.toPass))

theorem same (u : At x j i p) (v : At x j i q) : p=q := by
  induction u generalizing q with
  | start a f =>
    cases v with
    | start b g =>
      exact fixed a b (Nat.le_antisymm (f.first _ g.clock) (g.first _ f.clock))
  | step _ c ih =>
    cases v with
    | step w d =>
      have e := ih w
      subst_vars
      exact sameNext c d

theorem least (t : Nat) (a : ∃q,Pass x j p q ∧ q.tick=t) :
    ∃q,Next x j p q := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases e : ∃r,Pass x j p r ∧ r.tick<t
    · obtain ⟨r,b,l⟩ := e
      exact ih _ l ⟨r,b,rfl⟩
    obtain ⟨q,b,w⟩ := a
    exact ⟨q,b,fun r g => w.symm ▸ Nat.le_of_not_gt (fun l => e ⟨r,g,l⟩)⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Route
