import Rule30.CouplerStripeSelectBankVoteEastRulerSuffixResult

/-! At every multiple of a common clock, the western
scan selects one of a strictly increasing sequence of marker
depths. No growth condition on the first payload is needed. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program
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

structure Ranks (x : Row) (s : Nat) (q : Nat → Point) : Prop where
  clock : Clock x s
  ready : ∀i,Bridge.Ready x (q i)
  time : ∀i,(q i).tick=pulse s i

variable {x : Row} {j s i k : Nat} {q : Nat → Point}

theorem ranks (h : Seed x j) (c : Clock x s) : ∃q,Ranks x s q := by
  have f (i : Nat) := Bridge.existsPoint h (atTime c i)
  let q := fun i => Classical.choose (f i)
  have z (i : Nat) : (q i).tick=pulse s i ∧ Bridge.Ready x (q i) :=
    Classical.choose_spec (f i)
  exact ⟨q,c,fun i => (z i).2,fun i => (z i).1⟩

theorem Ranks.next (a : Ranks x s q) (h : Seed x j) (i : Nat) :
    Bridge.marker (q (i+1))<Bridge.marker (q i) := by
  have v : Visit x (q (i+1)).tick (q (i+1)).slot (q (i+1)).side := a.ready _
  rw [a.time,twice,←a.time] at v
  exact earlier h (a.ready i) v

theorem Ranks.far (a : Ranks x s q) (h : Seed x j) (l : i<k) :
    Bridge.marker (q k)<Bridge.marker (q i) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases e : i=k
    · rw [e]
      exact a.next h k
    exact Int.lt_trans (a.next h k) (ih (by omega))

theorem Ranks.deep (a : Ranks x s q) (h : Seed x j) (i : Nat) :
    Bridge.marker (q i)< -14-↑i := by
  have v : Visit x (q i).tick (q i).slot (q i).side := a.ready _
  rw [a.time] at v
  exact depth h a.clock v

theorem Ranks.scaled (a : Ranks x s q) (h : Seed x j) (d : Nat) :
    Ranks x (s*(2*d+1)) (fun i => send (q i) d) := by
  refine ⟨multiple a.clock _ (Nat.succ_pos _),fun i => sent h (a.ready i) d,?_⟩
  intro i
  simp only [send,a.time,pulse,Nat.mul_right_comm s]

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Program
