import Rule30.TwoReachRaceCollision

/-!
On each bank opening, time is a real second operand. It can be
read before the pulse, at the pulse, and at final carry production.
The resulting carry and elapsed low digit drive another update in
the same run using only blank intervening rays.
-/
namespace Rule30.Two.Reach.Race.Timed
open Feedback.Five.Arrival
open Rotor.Front.Pair.Compass
open DoubleTape
open Receiver.Socket
open Ruler (frame)

def Setup.release (b : Setup) (x : Row) (m : Nat) :=
  frame (inlet x) (b.step*m+b.handoff)

def Setup.carry (b : Setup) (m n : Nat) :=
  decide (m=n) && decide (b.value+1=4^(b.width+1))

def Setup.mixed (b : Setup) (x : Row) (m : Nat) :=
  Corridor.output (b.release x m) (b.ray 0) b.start

structure Cycle (b : Setup) (x : Row) (k z n m : Nat) : Prop where
  bank : Transfer.Add (frame (inlet x) (b.step*m)) b.width b.value (decide (m=n))
  early : ∀ u, u≤5911 →
    b.read k u (frame (inlet x) (b.step*m+u))=(z+m)%2^(k+1)
  last : b.read k b.handoff (b.release x m)=(z+m)%2^(k+1)
  gap : Corridor (b.release x m) (b.ray 0) b.start (decide ((z+m)%2=1)) (b.carry m n)

variable {b : Setup} {x : Row} {k z n m : Nat}

theorem Cycle.write (a : Cycle b x k z n m) :
    b.mixed x m=(decide ((z+m)%2=1) ^^ b.carry m n) := a.gap.write

theorem Cycle.wrap (a : Cycle b x k z n n) :
    b.mixed x n=(decide ((z+n)%2=1) ^^ decide (b.value+1=4^(b.width+1))) := by
  rw [a.write,Setup.carry,decide_eq_true rfl,Bool.true_and]

theorem Cycle.hold (a : Cycle b x k z n m) (le : m<n) :
    b.mixed x m=decide ((z+m)%2=1) := by
  rw [a.write,Setup.carry,decide_eq_false (Nat.ne_of_lt le),Bool.false_and,Bool.xor_false]

theorem Packed.cycle (a : Packed b x k z)
    (r : Record (Feedback.Five.Arrival.size (b.mult*n)) x) (le : m≤n) :
    Cycle b x k z n m := by
  have f := a.bank.run r le
  have h := (b.limit 0).2
  refine ⟨f,a.read r le,a.read_last r le,h,?_,?_,?_,?_⟩
  · exact (a.last r le _ (b.ordered (Nat.zero_le _)) h).trans (b.digit _)
  · intro i lo hi
    exact (a.last r le _ (Int.le_trans (b.ordered (Nat.zero_le _))
      (Int.le_of_lt lo)) hi).trans (b.silent i lo hi _)
  · have v := f.2.2.2.2.2
    rw [Transfer.overflow,Direction.Cascade.last,←Ruler.add,←Ruler.add] at v
    exact v
  rw [Setup.release,Ruler.add]
  exact a.bank.guard r le

end Rule30.Two.Reach.Race.Timed
