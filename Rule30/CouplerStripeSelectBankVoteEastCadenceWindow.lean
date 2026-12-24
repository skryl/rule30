import Rule30.CouplerStripeSelectBankVoteEastCadenceCost

/-! The same cadence serves any block length. Once r is
at least 4b + 14n, the earliest launch has room for the complete
block at the address of rank r + n. -/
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

theorem burn (b : Nat) : 2^b*16^(4*b)≤20^(4*b) := by
  rw [Nat.pow_mul,Nat.pow_mul,←Nat.mul_pow]
  exact Nat.pow_le_pow_left (by decide) b

theorem ratio (n : Nat) : 16^(15*n)≤20^(14*n) := by
  rw [Nat.pow_mul,Nat.pow_mul]
  exact Nat.pow_le_pow_left (by decide +kernel) n

theorem rates (b n d : Nat) : 2^b*16^(4*b+15*n+d)≤20^(4*b+14*n+d) := by
  rw [Nat.pow_add,Nat.pow_add 16,Nat.pow_add 20,Nat.pow_add 20,
    ←Nat.mul_assoc,←Nat.mul_assoc]
  exact Nat.mul_le_mul (Nat.mul_le_mul (burn b) (ratio n))
    (Nat.pow_le_pow_left (by decide) _)

theorem enough {s j r n b : Nat} (a : 0<s) (v : weight s j≤2^b) (l : 4*b+14*n≤r) :
    Room s j r (r+n) n := by
  let d := r-(4*b+14*n)
  have u := rates b n d
  rw [show 4*b+14*n+d=r by unfold d;omega,show 4*b+15*n+d=r+n by unfold d;omega] at u
  have f := Nat.mul_le_mul_right (20^r) (show 1≤s from a)
  rw [Nat.one_mul] at f
  exact Nat.le_trans (square (by omega))
    (Nat.le_trans (Nat.mul_le_mul_right _ v) (Nat.le_trans u f))

theorem threshold (s j n : Nat) (a : 0<s) :
    ∃r,∀i : Nat,r≤i → Room s j i (i+n) n := by
  have g : weight s j≤2^(weight s j) := Nat.le_of_lt Nat.lt_two_pow_self
  exact ⟨4*weight s j+14*n,fun _ l => enough a g l⟩

end Rule30.WriteChain.Select.Bank.Vote.East.Cadence
