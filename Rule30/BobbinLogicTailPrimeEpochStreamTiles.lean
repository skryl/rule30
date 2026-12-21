import Rule30.BobbinLogicTailPrimeEpochProgram

/-!
Bit-parallel certificates for many independent 24-tick experiments.
The arithmetic here is outside Rule 30, used by the kernel to check a
table. Each lane will be related to an ordinary physical register.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Program.Stream
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

variable {m n b j i : Nat}

private def stripe (m : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => 2^m * stripe m n + 1

private theorem product (m n : Nat) :
    stripe m n * (2^m-1)+1=2^(m*n) := by
  induction n with
  | zero => simp [stripe]
  | succ n ih =>
    rw [stripe,Nat.add_mul,Nat.mul_assoc,Nat.one_mul,Nat.add_assoc,
      Nat.sub_add_cancel (Nat.pow_pos (by decide)),←Nat.mul_add_one,ih,
      Nat.mul_succ,Nat.pow_add,Nat.mul_comm]

/-- Fill `n` independent `m`-bit lanes with `b`. -/
def tiles (m n b : Nat) := ((1 <<< (m*n))-1)/((1 <<< m)-1) * b

theorem tiles_succ (hm : 0<m) (n b : Nat) :
    tiles m (n+1) b=2^m * tiles m n b + b := by
  have eq (k : Nat) : ((1 <<< (m*k))-1)/((1 <<< m)-1) = stripe m k := by
    simp only [Nat.shiftLeft_eq,Nat.one_mul]
    apply Nat.div_eq_of_eq_mul_left (by have := Nat.one_lt_two_pow (Nat.ne_of_gt hm); omega)
    have := product m k
    omega
  rw [tiles,tiles,eq,eq,stripe,Nat.add_mul,Nat.mul_assoc,Nat.one_mul]

theorem tiled (hb : b<2^m) (hi : i<n) (hj : j<m) :
    (tiles m n b).testBit (m*i+j)=b.testBit j := by
  induction i generalizing n with
  | zero =>
    obtain _|n := n
    · omega
    rw [tiles_succ (by omega) n b,Nat.mul_zero,Nat.zero_add,
      Nat.testBit_two_pow_mul_add _ hb,if_pos hj]
  | succ i ih =>
    obtain _|n := n
    · omega
    rw [tiles_succ (by omega) n b,Nat.testBit_two_pow_mul_add _ hb,Nat.mul_succ,
      if_neg (by omega),show m*i+m+j-m=m*i+j by omega]
    exact ih (by omega)

/-- A low selection of one bit out of each group of 32. -/
theorem one {n : Nat} (hi : i<n) (hj : j<32) :
    (tiles 32 n 1).testBit (32*i+j)=decide (j=0) := by
  rw [tiled (by decide) hi hj,show 1=2^0 by decide,Nat.testBit_two_pow]
  simp [eq_comm]

end Field.Pair.Prime.Epoch.Half.Memory.Program.Stream
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
