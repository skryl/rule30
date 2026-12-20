import Rule30.BobbinRelayRailFifteenGrowthRepeat
import Rule30.BobbinRelayRailCountFeed

/-! Pack an entire forward cone into natural numbers. The pair of
boundary bits encodes its incoming trit. -/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth.Repeat
open RingScan Carry Shadow.Control Counter
set_option Elab.async false
set_option maxHeartbeats 1800000

def border : Carry → Nat
  | cold => 0
  | warm => 1
  | hot => 3

def nextBits (q : Carry) (w : Nat) :=
  w ^^^ ((w <<< 1) ||| (w <<< 2) ||| border q)

theorem next_ok (q : Carry) (w : Nat) :
    fill q w.testBit=(nextBits q w).testBit := by
  funext i
  simp only [nextBits,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_shiftLeft]
  match i with
  | 0 =>
    rw [fill]
    have e : (border q).testBit 0=q.opened := by cases q <;> decide
    simp [e]
  | 1 =>
    rw [fill]
    have e : (border q).testBit 1=q.bit := by cases q <;> decide
    simp [e]
  | i+2 =>
    rw [fill,push]
    have b : border q<2^2 := by cases q <;> decide
    have z := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b
      (Nat.pow_le_pow_right (by decide) (show 2≤i+2 by omega)))
    simp [z]

def manyBits : Trace → Nat → Nat
  | [],w => w
  | q::t,w => nextBits q (manyBits t w)

theorem many_ok (t : Trace) (w : Nat) :
    fillTrace t w.testBit=(manyBits t w).testBit := by
  induction t with
  | nil => rfl
  | cons q t ih => rw [fillTrace,ih,manyBits,next_ok]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Short.Growth.Repeat
