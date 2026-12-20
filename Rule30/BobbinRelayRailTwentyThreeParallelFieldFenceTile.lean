import Rule30.BobbinRelayRailTwentyThreeParallelFieldMeterAlarm
import Rule30.BobbinRelayRailTwentyThreeParallelFieldOffset

/-!
Measure repetitions on rays at every tick, without needing a
command counter. A small incoming trit prefix suffices even after
it ends, since no unknown boundary can advance more than two rays
in one tick. The unobserved part is padded with cold trits.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
open RingScan
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 14000000
set_option exponentiation.threshold 2048

namespace Field.Fence
open Fifteen Branch Pick Short Twin Stage Growth
open Carry Shadow.Control Counter
open Ripple (history)

variable {x y s : Tape} {n i j k t r l m h : Nat} {u v z : Trace} {w p : List Bool} {a b c : Bool}

def forecast : Trace → Nat → Nat → Nat
  | _,m,0 => m
  | [],m,t+1 => forecast [] (Repeat.nextBits cold m) t
  | q::u,m,t+1 => forecast u (Repeat.nextBits q m) t

theorem inner (q : Carry) (m j : Nat) :
    (Repeat.nextBits q m).testBit (j+2) =
      (m.testBit (j+2) ^^ (m.testBit (j+1) || m.testBit j)) := by
  simp only [Repeat.nextBits,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft,
    decide_eq_true (show 1≤j+2 by omega),decide_eq_true (show 2≤j+2 by omega),
    show j+2-1=j+1 by omega,show j+2-2=j by omega,Bool.true_and]
  have z : (Repeat.border q).testBit (j+2)=false := by
    cases q <;> simp [Repeat.border,Nat.testBit_succ]
  rw [z,Bool.or_false]

theorem fallback (e : Window x n (l+2) m.testBit) (hr : r<l+2) (ht : 2*t≤r) :
    steps x t (n+r)=(forecast [] m t).testBit r := by
  induction t generalizing x r m with
  | zero => rw [steps,forecast];exact e r hr
  | succ t ih =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤r by omega)
    rw [Nat.add_comm 2 j,←Nat.add_assoc,steps,push,Nat.add_assoc,Nat.add_assoc,
      ih e (by omega) (by omega), ih e (by omega) (by omega), ih e (by omega) (by omega)]
    have z (a k : Nat) :
        forecast [] (Repeat.nextBits cold a) k=Repeat.nextBits cold (forecast [] a k) := by
      clear ih e
      induction k generalizing a with
      | zero => rfl
      | succ k h =>
        rw [forecast,forecast]
        exact h _
    rw [forecast,z,inner]

theorem read (f : Future x n u) (e : Window x n (l+2) m.testBit)
    (hr : r<l+2) (ht : 2*t≤2*u.length+r) :
    steps x t (n+r)=(forecast u m t).testBit r := by
  induction t generalizing x u m with
  | zero => rw [steps,forecast];exact e r hr
  | succ t ih =>
    cases u with
    | nil => exact fallback e hr (by simpa using ht)
    | cons q u =>
      obtain ⟨a,b⟩ := future_cons.mp f
      have y := Twin.move e
      rw [a] at y
      rw [forecast,show t+1=1+t by omega,steps_add]
      exact ih b y (by rw [List.length_cons] at ht;omega)

end Field.Fence

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
