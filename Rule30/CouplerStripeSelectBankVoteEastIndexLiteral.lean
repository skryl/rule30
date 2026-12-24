import Rule30.CouplerStripeSelectBankVoteEastIndexCase

/-! For the same strict eastern input, equality of the
computed answers is equivalent to equality of the corresponding
initial block. This operation preserves the prefix order. -/
namespace Rule30.WriteChain.Select.Bank.Vote.East.Index
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

open Carrier (ray Agree)
attribute [local irreducible] Carrier.ray
open Switch.Register (right Shared Cycle)
attribute [local irreducible] Switch.Register.right
open Bridge (Point place)
attribute [local irreducible] Strip.cutoff Strip.lag Strip.required

variable {x y z : Row} {j n i k : Nat} {p : Point} {w : Nat → Bool} {c : Bool}

theorem literal (u : Shared (Depth.slot p.slot+1) y z)
    (f : Loaded y j p w (Bridge.output z j p) n c) :
    Match w (Bridge.output z j p) (2*n) ↔ Shared (place p (2*n)+1) y z := by
  rw [←Bridge.before u j]
  exact ⟨fun m i l => (value f l).trans (m i l),fun m i l => (value f l).symm.trans (m i l)⟩

theorem test (u : Shared (Depth.slot p.slot+1) y z)
    (g : Run x y j i n p w (Bridge.output z j p) k c) :
    Full y p n ↔ Shared (place p (2*n)+1) y z :=
  g.equal.trans (literal u g.data)

theorem input (u : Shared (Depth.slot p.slot+1) y z)
    (g : Run x y j i n p w (Bridge.output z j p) k c) :
    Shared (place p k+1) y z ∧ y (place p k)≠z (place p k) := by
  obtain ⟨v,b⟩ := difference g.data g.priority
  have a := (Bridge.before u j k).mp v
  refine ⟨a,?_⟩
  intro e
  apply b
  apply (Bridge.sameOutput a j 0).mpr
  rw [Switch.Register.start,Switch.Register.start,e]

end Rule30.WriteChain.Select.Bank.Vote.East.Index
