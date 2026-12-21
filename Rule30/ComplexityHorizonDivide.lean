import Rule30.ComplexityHorizon

/-! Remove the high part of a packed history and use the second part
from the very same orbit at its later date. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan

namespace Field.Pair.Prime
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 10000
set_option exponentiation.threshold 2048
namespace Horizon
variable {x : Tape} {n i w a b t : Nat}

theorem lower (h : Seen x n t (a+4^t*b)) : Seen x n t a := by
  induction t generalizing x a with
  | zero => trivial
  | succ t ih =>
    rw [Seen,Nat.pow_succ,Nat.mul_comm (4^t),Nat.mul_assoc] at h
    rw [Seen]
    refine ⟨by have := h.1;omega, ih ?_⟩
    rw [show (a >>> 2) + 4^t*b = (a + 4*(4^t*b)) >>> 2 by
      simp only [Nat.shiftRight_eq_div_pow];omega]
    exact h.2

theorem separate (h : Seen x n (t+i) (a+4^t*b)) (lo : a<4^t) :
    Seen x n t a ∧ Seen (steps x t) n i b := by
  obtain ⟨p,q⟩ := h.split
  refine ⟨lower p,?_⟩
  rw [Nat.shiftRight_eq_div_pow,Nat.pow_mul,show (2:Nat)^2=4 by rfl,
    Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),Nat.div_eq_of_lt lo,Nat.zero_add] at q
  exact q

end Horizon
end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
