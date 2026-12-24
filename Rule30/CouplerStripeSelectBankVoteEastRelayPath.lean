import Rule30.CouplerStripeSelectBankVoteEastRelayMode

/-! The same candidate family as Route provides a
strictly advancing launch after every finite delivery request.
The clocks and all previously rejected candidates are unique. -/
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

variable {x : Row} {j i : Nat} {p q r : Point} {w : Span}

theorem least (t : Nat) (a : ∃q,Pass x j w p q ∧ q.tick=t) :
    ∃q,Next x j w p q := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases e : ∃r,Pass x j w p r ∧ r.tick<t
    · obtain ⟨r,b,l⟩ := e
      exact ih _ l ⟨r,b,rfl⟩
    obtain ⟨q,b,z⟩ := a
    exact ⟨q,b,fun r g => z.symm ▸ Nat.le_of_not_gt (fun l => e ⟨r,g,l⟩)⟩

theorem next (h : Seed x j) (a : Bridge.Ready x p) (w : Span) :
    ∃q,Next x j w p q := by
  obtain ⟨k,b,f,l⟩ := Route.base h a
  let d := Bridge.date x j p (2*(k-p.slot)+w.extra k+1)
  let q : Point := ⟨Route.tick p d,k,b⟩
  have t : d<Route.tick p d := by
    have v := Nat.mul_le_mul_right (4*d+1) (show 1≤p.tick*4 from f.tick.1)
    rw [Nat.one_mul] at v
    unfold Route.tick
    omega
  exact least q.tick ⟨q,⟨Route.later h f d,⟨d,rfl⟩,l,t⟩,rfl⟩

theorem sameNext (a : Next x j w p q) (b : Next x j w p r) : q=r :=
  Route.fixed a.ready b.ready (Nat.le_antisymm (a.earliest _ b.toPass) (b.earliest _ a.toPass))

theorem ready (u : At x j w i p) : Bridge.Ready x p := by
  cases u with
  | start a _ => exact a
  | step _ v => exact v.ready

theorem depth (u : At x j w i p) : 8+i≤p.slot := by
  induction u with
  | @start p a _ =>
    change Visit x p.tick p.slot p.side at a
    exact a.size
  | step _ v ih =>
    have := v.grows
    omega

theorem every (h : Seed x j) (w : Span) (i : Nat) : ∃p,At x j w i p := by
  induction i with
  | zero =>
    obtain ⟨s,_,g⟩ := bounded h
    obtain ⟨p,rfl,f⟩ := Bridge.existsPoint h g.clock
    exact ⟨p,.start f g⟩
  | succ i ih =>
    obtain ⟨p,a⟩ := ih
    obtain ⟨q,v⟩ := next h (ready a) w
    exact ⟨q,.step a v⟩

theorem same (u : At x j w i p) (v : At x j w i q) : p=q := by
  induction u generalizing q with
  | start a f =>
    cases v with
    | start b g =>
      exact Route.fixed a b (Nat.le_antisymm (f.first _ g.clock) (g.first _ f.clock))
  | step _ c ih =>
    cases v with
    | step z d =>
      have e := ih z
      subst_vars
      exact sameNext c d

end Rule30.WriteChain.Select.Bank.Vote.East.Relay
