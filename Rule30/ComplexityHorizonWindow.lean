import Rule30.ComplexityHorizon

/-! Predict the reliable tail of a field even after the input has
become unknown. A leading one shields one extra ray for a tick. -/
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

def agrees (w a b : Nat) := Repeat.border (readEnd (w-2) a) == (b%4)
def nex (a t : Nat) := a ^^^ ((a <<< 1) ||| (a <<< 2) ||| t)
def trim (a : Nat) := if a.testBit 0 then 1 else 2
def masked (w a t : Nat) := nex a t &&& (2^w-1)

theorem head (h : Window x n w a.testBit) (l : 2≤w) (e : agrees w a b=true) :
    Repeat.border (state (push x) (n+w))=b%4 := by
  have d : w-2+2=w := by omega
  have k := Twin.emit (l:=w-2) (w:=a) (n:=n) (x:=x) (by rw [d];exact h)
  rw [d] at k
  rw [k]
  exact beq_iff_eq.mp e

theorem forward (h : Window x n w a.testBit) (l : 2≤w) :
    Window (push x) n w (masked w a (Repeat.border (state (push x) n))).testBit := by
  have d : w-2+2=w := by omega
  have k := Twin.move (l:=w-2) (w:=a) (n:=n) (x:=x) (by rw [d];exact h)
  rw [d] at k
  intro j lj
  rw [masked,Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true lj,Bool.and_true]
  exact k j lj

theorem loose (a : Nat) : 1≤trim a ∧ trim a≤2 := by unfold trim;split <;> decide

theorem tail (h : Window x n w a.testBit) (l : 2≤w) :
    Window (push x) (n+trim a) (w-trim a) ((nex a 0) >>> trim a).testBit := by
  have d : w-2+2=w := by omega
  have k := Twin.move (l:=w-2) (w:=a) (n:=n) (x:=x) (by rw [d];exact h)
  rw [d] at k
  intro j lj
  have s := loose a
  rw [Nat.testBit_shiftRight,Nat.add_assoc,k (trim a+j) (by omega)]
  generalize state (push x) n = q
  change (nex a (Repeat.border q)).testBit _ = _
  rw [nex,nex,Nat.or_zero,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_xor]
  by_cases r : 2 ≤ trim a+j
  · have z := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (small q)
      (Nat.pow_le_pow_right (show 0<2 by decide) r))
    rw [z,Bool.or_false]
  have t : trim a+j=1 := by omega
  have y : a.testBit 0=true := by
    unfold trim at t
    split at t <;> first | assumption | omega
  rw [t,Nat.testBit_or]
  have g : (a <<< 1).testBit 1=true := by simp [y]
  simp [g]

end Horizon
end Field.Pair.Prime
end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel
