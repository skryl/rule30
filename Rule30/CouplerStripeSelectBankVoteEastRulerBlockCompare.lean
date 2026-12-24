import Rule30.CouplerStripeSelectBankVoteEastRulerBlockTransform

/-! Every code satisfying the half-period law gives
the same first mismatch, with its own fixed reference. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Block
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

variable {f g : Nat → Nat → Bool} {m i k : Nat}
variable {x : Row} {j n : Nat} {p r : Point} {q : Nat → Point}

theorem unique (a : Disagrees f m i) (b : Disagrees f m k) : i=k := by
  rcases Nat.lt_trichotomy i k with l|l|l
  · exact False.elim (a.2 (b.1 _ l))
  · exact l
  exact False.elim (b.2 (a.1 _ l))

theorem same (a : Changes f) (b : Changes g) (c : Disagrees f m k) :
    Disagrees g m k := by
  obtain ⟨i,u,e⟩ := factor (m+1) (by omega)
  rw [unique c (a.compare e)]
  exact b.compare e

theorem actual (a : Levels x p q) (h : Seed x j) (u : Reads x j p q m k r)
    (b : Counter g) : Disagrees g m k :=
  same (a.digits h).1.changes b.changes u.word

theorem raw (a : Levels x p q) (h : Seed x j) (u : Reads x j p q m k r)
    (b : Counter g) (l : i≤k) :
    right x r.tick (Bridge.marker (q i))=(g m i ^^ reference g i) := by
  rw [u.raw h a l,(actual a h u b).copy l]

end Rule30.WriteChain.Select.Bank.Vote.East.Ruler.Block
