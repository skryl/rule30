import Rule30.CouplerStripeSelectBankVoteEastCadenceClock

/-! The slot strictly advances on every selected clock.
All choices through a given rank survive arbitrary data from that
rank's payload westward. -/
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

variable {x y : Row} {j s r m : Nat} {p q : Point}

theorem one (h : Seed x j) (a : Pick x s r p) (b : Pick x s (r+1) q) :
    p.slot<q.slot := by
  obtain ⟨k,c,f,l⟩ := Route.base h a.ready
  have v := Route.later h f 1
  have e : Route.tick p 1=q.tick := by rw [Route.tick,b.time,step,a.time];omega
  rw [e] at v
  obtain ⟨d,_⟩ := East.fixed h v (show Visit x q.tick q.slot q.side from b.ready)
  exact d ▸ l

theorem increasing (h : Seed x j) (c : Clock x s)
    (a : Pick x s r p) (b : Pick x s m q) (l : r<m) : p.slot<q.slot := by
  induction m generalizing q with
  | zero => omega
  | succ m ih =>
    by_cases u : r=m
    · subst m
      exact one h a b
    obtain ⟨v,g⟩ := choose h c m
    exact Nat.lt_trans (ih g (by omega)) (one h g b)

theorem order (h : Seed x j) (c : Clock x s)
    (a : Pick x s r p) (b : Pick x s m q) (l : r≤m) : p.slot≤q.slot := by
  by_cases e : r=m
  · subst m
    rw [unique a b]
    exact Nat.le_refl _
  exact Nat.le_of_lt (increasing h c a b (by omega))

theorem retained (g : Pick x s m q) (u : Shared (Depth.slot q.slot+1) y x) :
    Pick y s m q := ⟨Route.keep g.ready u,g.time⟩

theorem west (l : p.slot≤q.slot) (u : Shared (Depth.slot q.slot+1) y x) :
    Shared (Depth.slot p.slot+1) y x :=
  fun i e => u i (by unfold Depth.slot at *;omega)

def History (x y : Row) (s m : Nat) :=
  ∀r : Nat,r≤m → ∀p,Pick x s r p ↔ Pick y s r p

theorem history (h : Seed x j) (c : Clock x s) (g : Pick x s m q)
    (u : Shared (Depth.slot q.slot+1) y x) : History x y s m := by
  intro r l p
  obtain ⟨z,b⟩ := choose h c r
  have v := retained b (west (order h c b g l) u)
  exact ⟨fun a => unique a b ▸ v,fun a => unique a v ▸ b⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Cadence
