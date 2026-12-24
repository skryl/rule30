import Rule30.CouplerStripeSelectBankVoteEastRelayStable

/-! A change at the last two delivered cells cannot alter
any earlier selected address or an earlier relayed pair. -/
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

variable {x y : Row} {j i n : Nat} {p q r : Point} {w : Span}

def Archive (x y : Row) (j : Nat) (w : Span) (i : Nat) :=
  ∀n : Nat,n≤i → ∀p,At x j w n p →
    At y j w n p ∧ Before y x j p (offset w p+2)

theorem past (a : At x j w i p) (l : n≤i) :
    ∃q,At x j w n q ∧ q.slot≤p.slot := by
  induction a with
  | @start p a f =>
    have e : n=0 := by omega
    subst n
    exact ⟨p,.start a f,Nat.le_refl _⟩
  | @step i p q a v ih =>
    by_cases e : n=i+1
    · subst n
      exact ⟨q,.step a v,Nat.le_refl _⟩
    obtain ⟨r,u,z⟩ := ih (by omega)
    have := v.grows
    exact ⟨r,u,by omega⟩

theorem save (h : Seed x j) (a : At x j w i p) (l : p.slot<q.slot)
    (u : Tail w q y x) : Archive x y j w i := by
  intro n b r g
  obtain ⟨s,f,e⟩ := past a b
  have m := same f g
  subst s
  have v : r.slot<q.slot := by omega
  have t := sender v u
  have z := deeper w v
  refine ⟨stable h g t,(Bridge.before (p:=r) (slot t) j _).mpr ?_⟩
  intro k o
  rw [Bridge.level] at o
  change edge w q+2≤place r (offset w r) at z
  rw [Bridge.level] at z
  exact u _ (by omega)

end Rule30.WriteChain.Select.Bank.Vote.East.Relay
