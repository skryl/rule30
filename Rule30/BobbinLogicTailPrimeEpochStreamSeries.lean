import Rule30.BobbinLogicTailPrimeEpochStreamPack
import Rule30.BobbinLogicTailPrimeEpochStreamCover

/-!
One lane contains a returning controller of d rays and two arbitrary
register bits. The first bit is sampled for its change on each beat.
A second run in the certificate can be used to test whether the second
output really depends on the first input. These are calculations to
prove the local rule, not extra orbits needed by the implementation.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
namespace Field.Pair.Prime.Epoch.Half.Memory.Program.Stream
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter

set_option Elab.async false
set_option maxRecDepth 18000
set_option maxHeartbeats 10000000

variable {d n i j k z : Nat}

def trail (d n z : Nat) : Nat → Nat
  | 0 => z
  | k+1 => batch (d+2) n (stack 2) (trail d n z k)

def path (d n z i k : Nat) : Tape := take (d+2) i (trail d n z k)

theorem motion (hi : i<n) (d z k : Nat) :
    Same (d+2) (path d n z i (k+1)) (fillTrace (stack 2) (path d n z i k)) :=
  batch_ok (by omega) hi _ _

def Ready (d n z : Nat) :=
  (trail d n z 16 &&& tiles (d+2) n (2^d-1))=z

theorem restored (hi : i<n) (h : Ready d n z) :
    Same d (path d n z i 16) (path d n z i 0) := by
  have a : 2^d-1<2^(d+2) := Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.pow_pos (by decide)) (by decide))
    (Nat.pow_le_pow_right (by decide) (by omega))
  intro j l
  have p := congrArg (fun w : Nat => w.testBit ((d+2)*i+j)) h.symm
  dsimp only at p
  rw [Nat.testBit_and,tiled a hi (by omega : j<d+2),Nat.testBit_two_pow_sub_one,
    decide_eq_true l,Bool.and_true] at p
  exact p.symm

def changes (d n z : Nat) : Nat → Nat
  | 0 => 0
  | k+1 =>
      let a := (trail d n z k ^^^ trail d n z (k+1)) >>> d
      changes d n z k ||| ((a &&& tiles (d+2) n 1) <<< k)

private theorem point (hi : i<n) (hj : j<d+2) (hk : k<d+2) (a : Nat) :
    ((a &&& tiles (d+2) n 1) <<< k).testBit ((d+2)*i+j) =
      (decide (k=j) && a.testBit ((d+2)*i)) := by
  have h : 1<2^(d+2) := Nat.one_lt_two_pow (by omega)
  have bit {i b : Nat} (e : i<n) (l : b<d+2) :
      (tiles (d+2) n 1).testBit ((d+2)*i+b)=decide (b=0) := by
    rw [tiled h e l,show 1=2^0 by decide,Nat.testBit_two_pow];simp [eq_comm]
  rw [Nat.testBit_shiftLeft,Nat.testBit_and]
  by_cases p : k≤j
  · rw [show (d+2)*i+j-k=(d+2)*i+(j-k) by omega,bit hi (by omega)]
    by_cases q : k=j
    · simp [q]
    simp [q,show j-k≠0 by omega]
  rw [decide_eq_false (show k≠j by omega),Bool.false_and]
  obtain _|i := i
  · simp [show ¬j≥k by omega]
  rw [Nat.mul_succ,show (d+2)*i+(d+2)+j-k=(d+2)*i+(d+2+j-k) by omega,
    bit (by omega) (by omega),decide_eq_false (by omega : d+2+j-k≠0)]
  simp

theorem changed (hi : i<n) (hj : j<d+2) (hk : k≤d+2) (z : Nat) :
    (changes d n z k).testBit ((d+2)*i+j) =
      (decide (j<k) && (path d n z i j d ^^ path d n z i (j+1) d)) := by
  induction k with
  | zero => simp [changes]
  | succ k ih =>
    rw [changes,Nat.testBit_or,ih (by omega),point hi hj hk]
    by_cases e : k=j
    · subst k
      simp [path,take,Nat.testBit_shiftRight,Nat.add_comm d ((d+2)*i)]
    simp [e,show (j<k+1)↔(j<k) by omega]

def script (d n z i : Nat) := lane (d+2) (changes d n z 16) i

theorem scriptBit (hi : i<n) (hd : 14≤d) (hj : j<16) (z : Nat) :
    (script d n z i).testBit j=(path d n z i j d ^^ path d n z i (j+1) d) := by
  rw [script,lane,show 65536=2^16 by decide,Nat.testBit_mod_two_pow,
    Nat.testBit_shiftRight,changed hi (by omega) (by omega),decide_eq_true hj]
  rfl

end Field.Pair.Prime.Epoch.Half.Memory.Program.Stream
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
