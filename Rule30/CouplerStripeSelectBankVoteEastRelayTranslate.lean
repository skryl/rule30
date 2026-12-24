import Rule30.CouplerStripeSelectBankVoteEastRelayStream

/-! Explicit finite offline conversions between the two
answer representations. The forward map supplies its own earlier
prefix from the fixed strict east. No deeper initial data enter. -/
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

def tailWord (y : Row) (j : Nat) (p q : Point) (i : Nat) :=
  Bridge.output y j p (gap p q+i)

def join (x : Row) (j : Nat) (p q : Point) (a : Nat → Bool) (i : Nat) :=
  if i<gap p q then Bridge.output x j p i else a (i-gap p q)

def convert (x : Row) (j : Nat) (p q : Point) (n : Nat) (a : Nat → Bool) :=
  Bridge.output (Index.pack x j p (join x j p q a) (gap p q+n)) j q

def restore (x : Row) (j : Nat) (p q : Point) (n : Nat) (a : Nat → Bool) :=
  tailWord (Index.pack x j q a n) j p q

variable {x y : Row} {i n : Nat} {p q : Point}

theorem restoreCorrect (l : p.slot<q.slot) (h : Shared (Depth.slot q.slot+1) y x)
    (j : Nat) (b : i<n) :
    restore x j p q n (Bridge.output y j q) i=tailWord y j p q i := by
  let a := Bridge.output y j q
  let z := Index.pack x j q a n
  obtain ⟨f,g⟩ := Index.compiled x j q a n
  have e : Shared (Depth.slot q.slot+1) z y :=
    fun r v => (Flow.outside f _ v).trans (h r v).symm
  exact (overlap l e j n).mpr g _ b

theorem convertCorrect (l : p.slot<q.slot) (h : Shared (Depth.slot q.slot+1) y x)
    (j : Nat) (b : i<n) :
    convert x j p q n (tailWord y j p q) i=Bridge.output y j q i := by
  let a := join x j p q (tailWord y j p q)
  let z := Index.pack x j p a (gap p q+n)
  obtain ⟨f,g⟩ := Index.compiled x j p a (gap p q+n)
  have e : Shared (Depth.slot p.slot+1) z y :=
    fun r v => (Flow.outside f _ v).trans (Route.preceding l h r v).symm
  have s : Shared (place p (gap p q)+1) y x := by
    rw [show place p (gap p q)=Depth.slot q.slot by simpa [place,Flow.site] using sameSite l 0]
    exact h
  have u : Before z y j p (gap p q+n) := by
    intro k r
    rw [g k r]
    unfold a join
    by_cases v : k<gap p q
    · rw [if_pos v]
      exact ((Bridge.sameSchedule s j).1 _ v).symm
    rw [if_neg v,tailWord,Nat.add_sub_of_le (by omega)]
  have t := (Bridge.before e j _).mp u
  rw [sameSite l] at t
  exact Flow.equalOutput t _ _ _ (by unfold place Flow.site;omega)

end Rule30.WriteChain.Select.Bank.Vote.East.Relay
