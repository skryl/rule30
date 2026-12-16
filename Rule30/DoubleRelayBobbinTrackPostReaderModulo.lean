import Rule30.DoubleRelayBobbinTrackPostReaderReconstruct

/-! Recover the date and flight length from the raw arrival alone. One residue modulo five resolves the ambiguity left by integer division. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Reader
open Rotor.Front.Pair.Compass.Queue hiding pause
open Rotor.Front.Pair.Compass.Queue.Fast (Clock)
open HiddenTile.Ivy.Fifo (Word)
open HiddenTile.Ivy hiding gap
open ForwardLoom.Spur
open Walker (Hands)
set_option Elab.async false
set_option maxHeartbeats 1600000

namespace Leak

def coarse (r R : Nat) := R/(64361*2^r)
def turns (r R : Nat) := coarse r R + (R*3^r+5-coarse r R%5)%5
def origin (r R : Nat) := 2^r*turns r R
def span (r R : Nat) := (R-origin r R)/64360

theorem inversePower (r : Nat) : (2^r*3^r)%5=1 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_mul_mul_comm,Nat.mul_mod,ih]

variable {r R q k c : Nat}

theorem interval (l : c≤4*2^r) (b : R+64360*c=64361*2^r*q) :
    coarse r R≤q ∧ q≤coarse r R+4 := by
  have z : 0<64361*2^r := Nat.mul_pos (by decide) (Nat.two_pow_pos _)
  have e := Nat.mod_add_div R (64361*2^r)
  have u := Nat.mod_lt R z
  unfold coarse
  have v : 64360*c<64361*2^r*4 := by
    have := Nat.two_pow_pos r;omega
  constructor
  · apply Nat.le_of_mul_le_mul_left _ z
    omega
  apply Nat.le_of_not_lt
  intro d
  have h := Nat.mul_le_mul_left (64361*2^r) (show R/(64361*2^r)+5≤q by omega)
  rw [Nat.mul_add] at h
  omega

theorem resolution (e : R=2^r*q+64360*k) : (R*3^r)%5=q%5 := by
  rw [e,Nat.add_mul,Nat.mul_right_comm (2^r),Nat.add_mod,
    Nat.mul_mod (2^r*3^r),inversePower,Nat.mul_assoc 64360]
  have a : ∀n : Nat,(64360*n)%5=0 := fun n => by omega
  rw [a]
  omega

theorem extract (s : c+k=2^r*q) (l : c≤4*2^r) (e : R=2^r*q+64360*k) :
    turns r R=q ∧ origin r R=2^r*q ∧ span r R=k := by
  have a := interval l (R:=R) (q:=q) (by rw [Nat.mul_assoc];omega)
  have b := resolution e
  have z : turns r R=q := by unfold turns;omega
  refine ⟨z,by rw [origin,z],?_⟩
  rw [span,origin,z,e,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by decide)]

end Leak

end Rule30.DoubleRelay.Bobbin.Track.Post.Reader
