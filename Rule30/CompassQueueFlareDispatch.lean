import Rule30.CompassQueueBinarySynchrony
import Rule30.CompassQueueFlareFocusAge

/-! Calibrate any higher rank against a dyadic change of initial
age. The offset is common to both initial words. Bisection needs
only one comparison per intervening rank. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dispatch
open Fast (Clock)
open Pulse (Word)

def bisect (f : Nat → Bool) (k : Nat) : Nat → Nat → Nat
  | 0, u => u
  | d+1, u =>
    let mid := u+2^(k+d)
    bisect f k d (if f mid=f u then mid else u)

theorem split (f : Nat → Bool) (k d u : Nat)
    (h : f (u+2^(k+d))≠f u) :
    f (bisect f k d u+2^k)≠f (bisect f k d u) := by
  induction d generalizing u with
  | zero => exact h
  | succ d ih =>
    rw [bisect]
    apply ih
    split
    · rename_i a
      rw [a,show u+2^(k+d)+2^(k+d)=u+2^(k+d.succ) by rw [Nat.add_succ,Nat.pow_succ];omega]
      exact h
    assumption

variable (q : Clock) (k j : Nat)

def phase (j : Nat) := 2^j+2^(j+1)
def bitAt (u : Nat) := q.row (u+phase j) (q.tap (j+1))
def left := bisect (bitAt q j) k (j+1-k) 0
def offset := if bitAt q j (left q k j) then left q k j else left q k j+2^(j+1)
def turn := Focus.age q (offset q k j)

theorem complement (u : Nat) : bitAt q j (u+2^(j+1))=(!bitAt q j u) := by
  rw [bitAt,bitAt,Nat.add_right_comm]
  exact Bool.eq_not_of_ne (q.front ..).1

theorem different (h : k≤j+1) :
    bitAt q j (left q k j+2^k)≠bitAt q j (left q k j) := by
  apply split
  rw [Nat.add_sub_of_le h,complement]
  simp

theorem calibrated (h : k≤j+1) :
    bitAt q j (offset q k j)=true ∧ bitAt q j (offset q k j+2^k)=false := by
  have e := different q k j h
  unfold offset
  split
  · rename_i a
    exact ⟨a,by rw [Bool.eq_not_of_ne e,a];rfl⟩
  rename_i a
  have d := Bool.eq_false_iff.mpr a
  rw [complement,Nat.add_right_comm (left q k j) _ (2^k),complement,
    Bool.eq_not_of_ne e,d]
  decide

theorem levels (h : k≤j+1) :
    (turn q k j).row (phase j) ((turn q k j).tap (j+1))=true ∧
    (turn q k j).row (phase j+2^k) ((turn q k j).tap (j+1))=false := by
  rw [turn,Focus.location,Focus.aged,Focus.aged,
    show offset q k j+(phase j+2^k)=offset q k j+2^k+phase j by omega]
  exact calibrated q k j h

theorem polarity (h : k≤j+1) : Focus.sense (turn q k j) j=true := by
  have e := (levels q k j h).1
  rw [phase,Bool.eq_not_of_ne ((turn q k j).front ..).1] at e
  exact e

def lead (j A : Nat) := phase j+2^(j+2)*A-A
theorem placed (j A : Nat) : lead j A+A=phase j+2^(j+2)*A := by
  apply Nat.sub_add_cancel
  have := Nat.mul_le_mul_right A (Nat.two_pow_pos (j+2))
  omega

theorem high (h : k≤j+1) (A : Nat) :
    (turn q k j).row (lead j A+A) ((turn q k j).tap (j+1))=true := by
  rw [placed,Clock.periodic _ _ _ _ _ ((turn q k j).decrease _)]
  exact (levels q k j h).1

theorem low (h : k≤j+1) (A : Nat) :
    (turn q k j).row (lead j A+A+2^k) ((turn q k j).tap (j+1))=false := by
  rw [placed,Nat.add_right_comm,Clock.periodic _ _ _ _ _ ((turn q k j).decrease _)]
  exact (levels q k j h).2

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Dispatch
