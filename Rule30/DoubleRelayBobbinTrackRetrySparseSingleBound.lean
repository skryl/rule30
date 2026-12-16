import Rule30.DoubleRelayBobbinTrackRetrySparseSingleStep
import Rule30.DoubleRelayBobbinTrackRetrySparseFlight

/-! A lower and upper bound for persistent storage, independent of
input size. The panel period and the width of the original tape
are absent from both bounds. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry.Sparse.Single
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false

variable (p : CTS.Program) (g : Nat) (w : Word)
local notation "X" => Encoding.row (Queue.code p) w
local notation "F" => trace g X

theorem layout (n : Nat) :
    Layout (memory p g F n) n (w.take n) ((tape p w n).drop (w.length-n)) := by
  rw [learned]
  by_cases l : n≤w.length
  · obtain ⟨f,h,_,y⟩ := early_at p g w l
    rw [y]
    exact layout_early h
  rw [late_at p g w (by omega),List.take_of_length_le (by omega),
    Nat.sub_eq_zero_of_le (by omega),List.drop_zero]
  exact layout_late p w n (by omega)

theorem growth (n : Nat) :
    (tape p w n).length≤w.length-n+n*largest p := by
  induction n with
  | zero => rw [Nat.sub_zero,Nat.zero_mul,Nat.add_zero];exact Nat.le_refl _
  | succ n ih =>
    have b : (patch p (3*n) (tape p w n)).length≤largest p := by
      unfold patch Queue.production
      split
      · exact Queue.maxBound (List.mem_ofFn.mpr ⟨_,rfl⟩)
      exact Nat.zero_le _
    rw [tape_next,nextTape,List.length_append,List.length_tail,Nat.succ_mul n]
    omega

private theorem low (v : Word) : 7*Queue.body v+6≤6*2^(3*v.length) := by
  induction v with
  | nil => decide
  | cons b v ih =>
    rw [Queue.body,List.length_cons,Nat.mul_succ 3,Nat.pow_add]
    cases b <;> simp only [Bool.toNat_true,Bool.toNat_false] <;> omega

theorem size (n : Nat) :
    2^(3*n)≤7*memory p g F n+1 ∧ memory p g F n<2^(3*n+3*(n*largest p)) := by
  obtain ⟨a,b⟩ := layout p g w n
  have lo := Nat.le_trans (low (w.take n)) (Nat.mul_le_mul_left 6
    (Nat.pow_le_pow_right (by decide : 0<2) (show 3*(w.take n).length≤3*n by omega)))
  have hi := Nat.lt_of_lt_of_le (Queue.bounded ((tape p w n).drop (w.length-n)))
    (Nat.pow_le_pow_right (by decide : 0<2) (show
      3*((tape p w n).drop (w.length-n)).length≤3*(n*largest p) by
        rw [List.length_drop];have := growth p w n;omega))
  have z := Nat.mul_le_mul_left (2^(3*n)) hi
  rw [Nat.pow_add]
  rw [Nat.mul_add,Nat.mul_one] at b
  rw [Nat.mul_succ] at z
  omega

end Rule30.DoubleRelay.Bobbin.Track.Retry.Sparse.Single
