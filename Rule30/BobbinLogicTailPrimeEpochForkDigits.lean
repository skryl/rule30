import Rule30.BobbinLogicTailPrimeEpochForkRails

/-!
After finite settling, every assignment on any finite prefix of the
registers recurs with the expected power-of-two period. The rest
of the row need never be initialized to make this happen.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
open Rule30.Carrier (ray Agree)

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 3000000


open Rule30.Transit Rule30.Transit.Wake
namespace Registers
open Ruler.Tapped.Flow (Bits Digital)
open Arithmetic (Tape)

def booked (x : Row) (s : Nat) : Bits :=
  fun q i => ray x (2*delay (rate i)+(s+3*q)) (slot x i)

variable {x z : Row} {s : Nat}

theorem Seed.digital (h : Seed x s) (u : Nat) : Digital (booked x u) := by
  intro i q
  have g := h.late i (2*delay (rate i)) (by omega)
  rw [booked,booked,Nat.mul_add,← Nat.add_assoc u,show 3*2^i=rate i by rfl,Carrier.add,g.flip,← Carrier.add]

theorem Seed.actual (h : Seed x s) (u q i : Nat) (lo : delay (rate i)≤u+3*q) :
    booked x u q i=ray x (u+3*q) (slot x i) := by
  have f := (h.late i _ lo).double.multiple (extent (rate i)+1)
  rw [Nat.mul_right_comm,Nat.mul_comm _ 2] at f
  rw [booked,Nat.add_comm,Carrier.add]
  exact f _ (Int.le_refl _)

theorem delay.mono {i m : Nat} (lo : i≤m) : delay (rate i)≤delay (rate m) := by
  have f : rate i≤rate m := Nat.mul_le_mul_left 3 (Nat.pow_le_pow_right (by decide) lo)
  have g : bound (rate i)≤bound (rate m) :=
    Nat.pow_le_pow_right (by decide) (Nat.add_le_add f f)
  exact Nat.mul_le_mul f (Nat.add_le_add_right (Nat.mul_le_mul_left 36 g) 1)

theorem Seed.wide (h : Seed z s) (m first : Nat) (w : Tape) :
    ∃ q, first≤q ∧ ∀ k j, j<m →
      ray z (3*(q+2^m*k)) (slot z j)=w j := by
  obtain ⟨q,_,eq⟩ := Lag.assign (h.digital 0) m w
  let b := max first (delay (rate m))
  have low := Wake.late m q b
  refine ⟨q+2^m*b,by unfold b at *;omega,fun k j l => ?_⟩
  have p := eq (b+k) j l
  have a : delay (rate j)≤0+3*(q+2^m*(b+k)) := by
    apply Nat.le_trans (delay.mono (Nat.le_of_lt l))
    rw [Nat.mul_add (2^m) b k]
    unfold b at *
    omega
  rw [h.actual _ _ _ a,Nat.zero_add,Nat.mul_add (2^m) b k,← Nat.add_assoc] at p
  exact p


end Registers
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.EpochFork
