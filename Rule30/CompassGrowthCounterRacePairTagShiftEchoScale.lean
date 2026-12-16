import Rule30.CompassGrowthCounterRacePairTagShiftPayloadCode

/-!
The first return takes 22c ticks. The first batch of generated
letters has length 2c−1. Its offspring therefore reach the head
one six-command group before the second physical return. Keeping
four more samples suffices to read them on time.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
namespace Shift
namespace Echo
open Payload (Stream span)

def room (n m c : Nat) := m+2≤c ∧ block n=2*c+m
def delay (c : Nat) := 22*c
def steps (c : Nat) := 22*(c-1)
def finalGroup (m c : Nat) := 2*(3*c+m)
def stopTime (m c : Nat) := 11*finalGroup m c
def sufficient (n m c : Nat) := room n m c ∧ 2^span m ∣ delay c

def pairsFor (m : Nat) := (6*m+12)*4096^((span m+11)/12)
def scaleFor (m : Nat) := (2*pairsFor m+m+2)/13-1

variable {n m c t : Nat}

theorem old (a : room n m c) : Payload.room n m := by
  unfold room at a;unfold Payload.room;omega

theorem rewind (a : room n m c) :
    steps c+delay c=Payload.gap n m ∧ steps c+stopTime m c=Payload.stopTime n m ∧
      span m+22<delay c := by
  unfold room at a
  unfold steps delay stopTime finalGroup Payload.gap Payload.count
    Payload.stopTime close Payload.phaseIn span;omega

theorem fits (m : Nat) : sufficient (scaleFor m) m (pairsFor m) := by
  have e (j : Nat) : 6*m+12≤(6*m+12)*4096^j ∧
      (2*((6*m+12)*4096^j)+m+2)%13=0 := by
    induction j with
    | zero => rw [Nat.pow_zero,Nat.mul_one];omega
    | succ j ih => rw [Nat.pow_succ,←Nat.mul_assoc];omega
  have h : 6*m+12≤pairsFor m ∧ (2*pairsFor m+m+2)%13=0 := e _
  constructor
  · unfold room scaleFor block;omega
  have f : 2^span m ∣ 4096^((span m+11)/12) := by
    rw [show (4096:Nat)=2^12 by decide,←Nat.pow_mul]
    exact Nat.pow_dvd_pow _ (by omega)
  exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_left_of_dvd f _) _

end Echo

end Shift

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.PairTag
