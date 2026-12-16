import Rule30.DoubleRelayBobbinTrackInputCost
import Rule30.DoubleRelayBobbinTrackTwo

/-! Program and initial word bounds for the two-counter compiler.
The eight literal appendants are independent of the initial registers.
The source alphabet has 312 letters per instruction. A single output
contains at most two letters. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Binary
open Weave.Counter (Program)
open Weave.Counter.Small (symbols)
set_option Elab.async false
variable {n : Nat}

def baseBound (n : Nat) := 4*(936*n+2)
def payloadBound (n : Nat) := 16*baseBound n*(3*(1+20*baseBound n))

theorem base_bound (n : Nat) : (symbols n).B≤baseBound n := by
  have h := (symbols n).B_bound
  change (symbols n).B≤4*(3*(312*n)+2) at h
  unfold baseBound
  omega

theorem capacity_bound (p : Program (Fin n)) :
    (symbols n).capacity (Weave.Counter.Small.machine p)≤3*(1+20*(symbols n).B) :=
  (symbols n).capacity_tight _ (r:=2) (fun b x => Weave.Counter.Small.two p x b)

theorem payload_bound (p : Program (Fin n)) : (payload p).length≤payloadBound n := by
  rw [payload,Alphabet.program_length,Alphabet.size]
  have b := base_bound n
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ b)
    (Nat.le_trans (capacity_bound p) (by omega))

theorem appendants_bound (p : Program (Fin n)) :
    ((List.ofFn (source p).rules).map List.length).sum≤8*payloadBound n+56 := by
  change ((Shape.appendants (payload p)).map List.length).sum≤_
  rw [Shape.total]
  have := payload_bound p
  omega

theorem input_bound (p : Program (Fin n)) (s : Two.Config (Fin n)) :
    (input p s).length≤8*((2*max 1 (max s.x s.y)+1)*(payloadBound n+20*baseBound n)) := by
  apply Nat.le_trans ((symbols n).literal_bound (Weave.Counter.Small.machine p)
    (Weave.Counter.Small.input s))
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul (Nat.add_le_add_right (Weave.Counter.Small.smallInput s) _)
  have t := payload_bound p
  rw [payload,Alphabet.program_length] at t
  exact Nat.add_le_add t (Nat.mul_le_mul_left _ (base_bound n))

theorem direct (p : Program (Fin n)) (s : Two.Config (Fin n)) :
    (input p s).length≤8*((2*max 1 (max s.x s.y)+1)*
      ((payload p).length+20*(symbols n).B)) := by
  apply Nat.le_trans ((symbols n).literal_bound (Weave.Counter.Small.machine p)
    (Weave.Counter.Small.input s))
  rw [payload,Alphabet.program_length]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
    (Nat.add_le_add_right (Weave.Counter.Small.smallInput s) _))

end Rule30.DoubleRelay.Bobbin.Track.Binary
