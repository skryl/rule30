import Rule30.CouplerStripeRisePairResult

/-! Each digit specifies which of two physical writes will
come first. Space the two low bits by a third reset bit. -/
namespace Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair.Script
open Switch.Register (right Shared)
open Switch.Register (Cycle)
open Depth (spot slot)
attribute [local irreducible] Switch.Register.right
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 900000

def digit (b : Bool) := if b then 3 else 0

def code : List Bool → Nat
  | [] => 0
  | b::bs => digit b+8*code bs

def phase (bs : List Bool) := 40+code bs

def Sync (a m s n : Nat) := a+s=2^m*(41+n)

def skip (m s : Nat) := s+2^m*19

def jump (m s : Nat) (b : Bool) := s+2^m*(if b then 40 else 41)

variable {a m s n : Nat}

theorem start (bs : List Bool) : Sync (phase bs) 0 1 (code bs) := by
  simp only [Sync,phase,Nat.pow_zero,Nat.one_mul]
  omega

theorem half (b : Bool) (h : Sync a m s (b.toNat+2*n)) :
    Sync a (m+1) (jump m s b) n := by
  unfold Sync at h ⊢
  rw [Nat.mul_add,Nat.mul_add] at h
  rw [jump,Nat.pow_succ,Nat.mul_assoc,Nat.mul_add 2,Nat.mul_add]
  cases b <;> simp only [Bool.toNat,if_true,Bool.false_eq_true,if_false,Nat.mul_zero,
    Nat.mul_one] at h ⊢ <;> omega

theorem splitDigit (b : Bool) (n : Nat) :
    digit b+8*n=b.toNat+2*(b.toNat+2*(false.toNat+2*n)) := by
  cases b <;> simp [digit] <;> omega

theorem first (b : Bool) (h : Sync a m s (digit b+8*n)) :
    Sync a (m+1) (jump m s b) (b.toNat+2*(false.toNat+2*n)) :=
  half b (by rwa [←splitDigit])

end Rule30.WriteChain.Select.Bank.Vote.Rise.Offset.Stop.Delay.Pair.Script
