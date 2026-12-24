import Rule30.CouplerStripeRiseOffsetBound
import Rule30.CouplerStripeRiseOffsetPhase

/-! In the full far clock, every finite eastern window returns
at a sufficiently divisible date. At zero offset non-seed inputs
eventually select their initial first high. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

variable {x : Row} {a b m v : Nat} {r : Int} {f : Nat → Nat}

theorem classified (p : Pivot.Enabled x) :
    Deep x a b f ↔ a≤b ∧ x=frame (Depth.base true) (b-a) :=
  (criterion p).trans (aligned p)

theorem unshifted (p : Pivot.Enabled x) :
    Deep x 0 0 f ↔ x=Depth.base true :=
  (criterion p).trans (originalOnly p)

theorem initial (p : Pivot.Enabled x) (d : x≠Depth.base true) :
    ∃r,First x r ∧ Mismatch x 0 0 r := by
  obtain ⟨i,h⟩ := mismatch p 0 0 (fun g => d ((originalOnly p).mp g))
  have l := h.limit
  have c : Diff x (Depth.base true) i := by simpa [frame,tick] using h.point
  refine ⟨i,⟨by omega,?_,?_⟩,h⟩
  · have e := c.bit
    rw [Depth.origin _ _ (by omega)] at e
    exact (show ∀z : Bool,z≠false → z=true by decide) _ e
  exact fun j u w => (c.east _ (by omega)).trans (Depth.origin _ _ w)

theorem recurringRay (p : Pivot.Enabled x) (m n : Nat) :
    Cycle x (-14-↑m) (tick (2^m*n)) := by
  have e := ((clock p 1).extend m).times n
  unfold tick at e ⊢
  rw [Nat.mul_one,Nat.mul_assoc] at e
  exact e

theorem returnAt (p : Pivot.Enabled x) (l : -14-↑m≤r) (v : Nat) :
    Cycle x r (tick (unit m v)) :=
  fun _ g => recurringRay p m (2*v+1) _ (Int.le_trans l g)

theorem pinned (p : Pivot.Enabled x) (d : Mismatch x 0 0 r) (l : -15-↑m<r)
    (v : Nat) : Visit x (tick (unit m v)) r :=
  d.stop (m:=m) (v:=v) p l (by omega) (positive m v)

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset
