import Rule30.CopperGuardTimer

/-!
The clock polarity correction can be obtained online, without
replaying its earlier calibration history. Sample the next tap
at the end of the pop interval. One bit of the adjusted strobe
time removes its data dependence. The result is exactly the
original, data-independent lag.
-/
namespace Rule30.Copper.GuardTimer
open Rotor.Front.Pair.Compass
open Pulse (Word)
open Queue.Fast (Clock)
open Queue.Binary (age body pop)
open GuardBeacon (bias due anchor lag)

def parity (k n : Nat) (b : Bool) :=
  decide (residual k n b / 2^(k+2) % 2=1)

def correction (k n : Nat) (b bit : Bool) :=
  if bit=parity k n b then 0 else 2^(k+2)

variable (c : Clock) (k : Nat) (b : Bool) (w : Word)

theorem popDate :
    due c k (b::w)+pop k b=anchor c k+2^(k+2)*(body w+2) := by
  have e : age k (b::w)+pop k b=age (k+1) w := by
    rw [age,body,pop,age,Nat.pow_succ,Nat.mul_assoc,←Nat.mul_add]
    congr 1
    cases b <;> simp [Bool.toNat] <;> omega
  rw [due,Nat.add_assoc,e,GuardSentinel.anchorGap,anchor,Nat.add_assoc (bias c k)]

theorem popBit :
    c.row (due c k (b::w)+pop k b) (c.tap (k+2))=
      (c.row (anchor c k) (c.tap (k+2)) ^^ decide (body w%2=1)) := by
  rw [popDate,c.stride,show (body w+2)%2=body w%2 by omega]

theorem tailBit : parity k (due c k (b::w)) b=w.headD true := by
  rw [parity,phase]
  cases w with
  | nil => rfl
  | cons a w =>
    rw [body]
    cases a <;> simp [Bool.toNat] <;> omega

theorem corrected :
    correction k (due c k (b::w)) b (c.row (due c k (b::w)+pop k b) (c.tap (k+2)))=
      GuardBeacon.lag c k := by
  rw [correction,popBit,parity,phase,GuardBeacon.lag]
  by_cases a : body w%2=1
  · rw [decide_eq_true a,decide_eq_false (by omega)]
    cases c.row (anchor c k) (c.tap (k+2)) <;> rfl
  rw [decide_eq_false a,decide_eq_true (by omega)]
  cases c.row (anchor c k) (c.tap (k+2)) <;> rfl

theorem choice (n : Nat) (bit : Bool) :
    correction k n b bit=0 ∨ correction k n b bit=2^(k+2) := by
  rw [correction]
  split <;> simp

theorem reverse (n : Nat) (bit : Bool) :
    correction k n b (!bit)≠correction k n b bit := by
  unfold correction
  have := Nat.two_pow_pos (k+2)
  cases bit <;> cases parity k n b <;> simp <;> omega

end Rule30.Copper.GuardTimer
