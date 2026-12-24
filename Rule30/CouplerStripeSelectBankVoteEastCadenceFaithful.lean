import Rule30.CouplerStripeSelectBankVoteEastCadenceChange

/-! On each scan the answer word and the word of
immediate versus delayed transfers both distinguish every
possible stored block. No cells farther west affect either. -/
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

variable {x y z : Row} {j n : Nat} {p q : Point}

def Timing (y z : Row) (j : Nat) (p q : Point) (n : Nat) :=
  ∀i : Nat,i<n → (Relay.Immediate y j p (Relay.gap p q+i) ↔
    Relay.Immediate z j p (Relay.gap p q+i))

theorem start (l : p.slot≤q.slot) : place p (Relay.gap p q)=Depth.slot q.slot :=
  by simpa [place,Flow.site] using position l 0

theorem answers (l : p.slot≤q.slot) (u : Shared (Depth.slot q.slot+1) y z)
    (j n : Nat) :
    Relay.Same y z j p (Relay.gap p q) n ↔ Shared (place q n+1) y z := by
  have f := u
  rw [←start l] at f
  rw [Relay.segment f j n,position l]

theorem timing (l : p.slot≤q.slot) (u : Shared (Depth.slot q.slot+1) y z)
    (a : Flow.Beacon z j) (g : Depth.slot p.slot+1<↑j) (n : Nat) :
    Timing y z j p q n ↔ Shared (place q n+1) y z := by
  constructor
  · intro e
    have b : ∀k : Nat,k<Relay.gap p q+n → (Relay.Immediate y j p k ↔ Relay.Immediate z j p k) := by
      intro k v
      by_cases m : k<Relay.gap p q
      · unfold Relay.Immediate
        rw [Flow.equalPause u _ _ _ (by unfold Relay.gap at m;unfold Flow.site Depth.slot;omega)]
      have d := e (k-Relay.gap p q) (by omega)
      rwa [Nat.add_sub_of_le (by omega)] at d
    rw [←position l n]
    exact Flow.recover a g (west l u) _ _ b
  intro e i b
  unfold Relay.Immediate
  rw [←position l n] at e
  rw [Flow.equalPause e _ _ _ (by unfold place Flow.site;omega)]

theorem faithful (h : Seed x j) (b : Bridge.Ready x q) (l : p.slot≤q.slot)
    (u : Shared (Depth.slot q.slot+1) y x) (v : Shared (Depth.slot q.slot+1) z x)
    (n : Nat) :
    (Relay.Same y z j p (Relay.gap p q) n ↔ Shared (place q n+1) y z) ∧
    (Timing y z j p q n ↔ Shared (place q n+1) y z) := by
  have s : Shared (Depth.slot q.slot+1) y z := fun r m => (u _ m).trans (v _ m).symm
  have k := h.size
  have a := Flow.inherits (beacon h) (Route.east b v) (by omega)
  exact ⟨answers l s j n,timing l s a (by have := Flow.negative p.slot;omega) n⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Cadence
