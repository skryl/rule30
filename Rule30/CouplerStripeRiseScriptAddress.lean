import Rule30.CouplerStripeRiseScriptCode

/-! The first launch in each block and its partner carry ranks
m and m+2 in the chosen order. No rank search enters the treatment
of either reset digit. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair.Script
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def Index (a m s : Nat) := ∃v,a+s=unit m v

variable {a m n s : Nat}

theorem odd (h : Sync a m s (false.toNat+2*n)) :
    Index a m s := by
  refine ⟨20+n,?_⟩
  rw [h,unit,show 41+(false.toNat+2*n)=2*(20+n)+1 by simp;omega]

theorem carry (h : Sync a m s (true.toNat+2*n)) :
    Index a m (skip m s) := by
  refine ⟨30+n,?_⟩
  rw [skip,←Nat.add_assoc,h,unit,←Nat.mul_add,
    show 41+(true.toNat+2*n)+19=2*(30+n)+1 by simp;omega]

theorem fourth (h : a+s=2^m*(4*(2*n+1))) :
    Index a (m+2) s := by
  refine ⟨n,?_⟩
  rw [unit,Nat.pow_add,Nat.mul_assoc]
  exact h

theorem order (b : Bool) (h : Sync a m s (digit b+8*n)) :
    Index a (if b then m+2 else m) s ∧ Index a (if b then m else m+2) (skip m s) := by
  cases b with
  | false =>
    refine ⟨odd (n:=4*n) (by rwa [show false.toNat+2*(4*n)=digit false+8*n by simp [digit];omega]),
      fourth (n:=7+n) ?_⟩
    rw [skip,←Nat.add_assoc,h,←Nat.mul_add,
      show 41+(digit false+8*n)+19=4*(2*(7+n)+1) by simp [digit];omega]
  | true =>
    refine ⟨fourth (n:=5+n) ?_,carry (n:=1+4*n) ?_⟩
    · rw [h,show 41+(digit true+8*n)=4*(2*(5+n)+1) by simp [digit];omega]
    rwa [show true.toNat+2*(1+4*n)=digit true+8*n by simp [digit];omega]

theorem reset (h : Sync a m s (true.toNat+2*(false.toNat+2*n))) :
    Index a (m+1) s := by
  refine ⟨10+n,?_⟩
  rw [h,unit,Nat.pow_succ,Nat.mul_assoc,
    show 41+(true.toNat+2*(false.toNat+2*n))=2*(2*(10+n)+1) by simp;omega]

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair.Script
