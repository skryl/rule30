import Rule30.CouplerStripeSelectBankVoteEastCadenceTerminal

/-! Both inputs to the physical decision gate have
arrived. The first answer of the selected receiver is exactly
its one-tick Rule 30 write. -/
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

variable {x y : Row} {j s m n k : Nat} {q : Point}

theorem pass (h : Seed x j) (c : Clock x s) (a : Pick x s m q)
    (v : Room s j m m n) (b : Pick y s (m+1) (destination q k)) (l : k≤2*n) :
    Route.Pass y j q (destination q k) := by
  have u : Bridge.pair q (destination q k)=2*(k/2) := Index.pair (phase q) k
  have e : Bridge.pair q (destination q k)+1≤2*n+5 := by omega
  have w := budgeted h c a a (Nat.le_refl _) v y e
  have z : Relay.gap q q=0 := by simp [Relay.gap]
  rw [z,Nat.zero_add] at w
  have p : Visit x q.tick q.slot q.side := a.ready
  have g := p.tick.1
  have t : (destination q k).tick=q.tick*20 := by rw [b.time,step,←a.time]
  exact ⟨b.ready,⟨1,by rw [t,Route.tick];omega⟩,Index.grows (phase q) k,by omega⟩

theorem receiver (h : Seed x j) (a : Pick x s m q)
    (u : Shared (Depth.slot q.slot+1) y x)
    (b : Pick y s (m+1) (destination q k))
    (g : Route.Pass y j q (destination q k)) :
    Bridge.output y j (destination q k) 0=
        right y (tick s (m+1)+1) (Depth.slot (destination q k).slot) ∧
    Bridge.output y j (destination q k) 0=
        (!right y (tick s (m+1)) (Depth.slot (destination q k).slot)) := by
  have e := Route.receive h (Route.east a.ready u) g
  have t : Bridge.output y j (destination q k) 0=
      (!right y (destination q k).tick (Depth.slot (destination q k).slot)) :=
    (Route.scan h (Route.east a.ready u) b.ready).answer
  rw [b.time] at e t
  exact ⟨e,t⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Cadence
