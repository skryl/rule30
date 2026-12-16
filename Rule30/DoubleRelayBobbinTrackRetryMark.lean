import Rule30.DoubleRelayBobbinTrackContact

/-! One calibrated cell distinguishes the empty tape from both head
bits. The calibration comes from the common clock and address alone.
The separate cell that controls appending remains unchanged. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Retry
open HiddenTile.Ivy.Fifo (Word)
open Rotor.Front.Pair.Compass
set_option Elab.async false
variable (q : Queue.Panel) (j : Nat)

def reference := q.stream (2^(j+1)) (q.tap (j+2))

def delay := 2^j*(if reference q j then 1 else 3)

theorem delay_pos : 0<delay q j := Nat.mul_pos (Nat.two_pow_pos _) (by split <;> decide)

theorem delay_le : delay q j≤2^j*3 := Nat.mul_le_mul_left _ (by split <;> decide)

theorem zero (k : Nat) :
    q.stream (2^j*(4*k)) (q.tap (j+2))=decide (k%2=1) := by
  rw [←Nat.mul_assoc,show 2^j*4=2^(j+2) by rw [Nat.pow_add],q.active]

theorem half (k : Nat) :
    q.stream (2^j*(2+4*k)) (q.tap (j+2))=
      (reference q j ^^ decide (k%2=1)) := by
  rw [Nat.mul_add,←Nat.mul_assoc,show 2^j*4=2^(j+2) by rw [Nat.pow_add],
    ←Nat.pow_succ,q.stride]
  rfl

theorem sample (w : Word) :
    q.after (q.deck j w) (delay q j) (q.tap (j+2))=true ↔ w=[] := by
  rw [Queue.Panel.deck,q.clock,Queue.formula,delay,←Nat.mul_add]
  cases w with
  | nil =>
    rw [Queue.body]
    cases e : reference q j
    · exact iff_of_true ((zero q j 1).trans rfl) rfl
    exact iff_of_true ((half q j 0).trans (by rw [e];rfl)) rfl
  | cons b w =>
    rw [Queue.body]
    let n := Queue.body w
    have z := zero q j (2+2*n)
    rw [decide_eq_false (by omega : ¬(2+2*n)%2=1)] at z
    cases b <;> cases e : reference q j
    · rw [show 4+2*false.toNat+8*n+1+(if false=true then 1 else 3)=4*(2+2*n) by
        simp;omega,z];simp
    · rw [show 4+2*false.toNat+8*n+1+(if true=true then 1 else 3)=2+4*(1+2*n) by
        simp;omega,half,e,decide_eq_true (by omega : (1+2*n)%2=1)];simp
    · rw [show 4+2*true.toNat+8*n+1+(if false=true then 1 else 3)=2+4*(2+2*n) by
        simp;omega,half,e,decide_eq_false (by omega : ¬(2+2*n)%2=1)];simp
    · rw [show 4+2*true.toNat+8*n+1+(if true=true then 1 else 3)=4*(2+2*n) by
        simp;omega,z];simp

end Rule30.DoubleRelay.Bobbin.Track.Retry
