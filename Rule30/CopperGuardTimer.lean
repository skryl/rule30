import Rule30.CopperGuardBeaconReader

/-!
The binary tape does not need to be parsed to advance the
retimed orbit. The leading power of an adjusted strobe number
is exactly the multiplier required for an appendant. The same
adjustment tests for empty. Rank and time remain unbounded.
-/
namespace Rule30.Copper.GuardTimer
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock)
open Queue.Binary (age body)
open GuardBeacon (due bias)

def residual (k n : Nat) (b : Bool) := n-(3+2*b.toNat)*2^k
def factor (k n : Nat) (b : Bool) := 2^(residual k n b).log2
def stop (k n : Nat) (b : Bool) := decide (residual k n b<2^(k+2))

variable (c : Clock) (k : Nat)

theorem offset (b : Bool) (w : Word) :
    residual k (due c k (b::w)) b=bias c k+2^(k+2)*(body w+1) := by
  have g : age k (b::w)=(3+2*b.toNat)*2^k+2^(k+2)*(body w+1) := by
    rw [age,body,Nat.pow_add,Nat.mul_comm (3+2*b.toNat),Nat.mul_assoc,←Nat.mul_add]
    congr 1
    omega
  rw [residual,due,g]
  omega

theorem small : residual k (due c k []) true=bias c k := by
  rw [residual,due,age,body,Bool.toNat_true,Nat.mul_comm (3+2*1)]
  omega

theorem lower (b : Bool) (w : Word) :
    2^(k+2+w.length)≤residual k (due c k (b::w)) b := by
  rw [offset,Nat.pow_add]
  exact Nat.le_trans (Nat.mul_le_mul_left _ (Queue.Binary.bounds w).1) (Nat.le_add_left _ _)

theorem upper (b : Bool) (w : Word) :
    residual k (due c k (b::w)) b<2^(k+2+w.length+1) := by
  have h := GuardBeacon.bound c k
  have a := Nat.mul_le_mul_left (2^(k+2)) (Queue.Binary.bounds w).2
  rw [show body w+2=body w+1+1 by omega,Nat.mul_add _ (body w+1),Nat.mul_one] at a
  rw [offset,Nat.add_assoc (k+2),Nat.pow_add _ (k+2)]
  omega

theorem scale (b : Bool) (w : Word) :
    factor k (due c k (b::w)) b=2^(k+2+w.length) := by
  have a := lower c k b w
  have h := Nat.two_pow_pos (k+2+w.length)
  have e : residual k (due c k (b::w)) b≠0 := by omega
  have l := (Nat.le_log2 e).mpr a
  have r := (Nat.log2_lt e).mpr (upper c k b w)
  exact congrArg (2^·) (show (residual k (due c k (b::w)) b).log2=k+2+w.length by omega)

theorem phase (b : Bool) (w : Word) :
    residual k (due c k (b::w)) b/2^(k+2)=body w+1 := by
  have a := GuardBeacon.bound c k
  rw [offset,Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt (by omega),
    Nat.zero_add]

theorem terminal (v : Word) :
    stop k (due c k v) (v.headD true)=true ↔ v=[] := by
  rw [stop,decide_eq_true_eq]
  cases v with
  | nil =>
    rw [List.headD_nil,small]
    have := GuardBeacon.bound c k
    exact iff_of_true (by omega) rfl
  | cons b w =>
    have a := Nat.pow_le_pow_right (by decide : 0<2)
      (show k+2≤k+2+w.length by omega)
    exact iff_of_false (Nat.not_lt_of_ge (Nat.le_trans a (lower c k b w))) (List.cons_ne_nil _ _)

end Rule30.Copper.GuardTimer
