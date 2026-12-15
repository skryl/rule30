import Rule30.TwoFiveJointLoad

/-!
A stationary joint-zero detector. The first input has arbitrarily
many base-four digits. The other is an independently placed
geometric marker. At the selected opening the geometric zero drives
subtraction from the first input. Its final physical borrow feeds
any five-state program. The program below accepts that borrow.
-/
namespace Rule30.Two.Feedback.Five.Joint
open Rotor.Front.Pair.Compass.DoubleTape
open Direction.Cascade (mirrored)
open Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket
open Ruler (frame)

def board (k a m n : Nat) (d : Device) :=
  FromRay.board (core k a m n d) (Transfer.floorRay k) (time k m) d

def distance (k m : Nat) (d : Device) :=
  FromRay.distance (Transfer.floorRay k) (time k m) d

def front (k a m n : Nat) (d : Device) (t : Nat) : Row := fun i =>
  run (board k a m n d) t (i+↑t+distance k m d)

def flag (a m n : Nat) := decide (m=n) && decide (a=0)
def accept := Device.key 4
def date (k m : Nat) := Receiver.date (time k m) accept

variable {x : Row} {k a n m i : Nat}

theorem physical (k a m n : Nat) (d : Device) (t : Nat) :
    front k a m n d t=frame (core k a m n d) t :=
  funext (FromRay.physical _ _ _ _ _)

theorem fits (small : a<4^(k+1)) : base k a<4^(k+1) := by
  unfold base mirrored
  omega

theorem actual (small : a<4^(k+1)) : mirrored (base k a) (k+1)=a := by
  unfold base mirrored
  omega

theorem add (f : Live x k a n) (small : a<4^(k+1)) (le : i≤n) :
    Transfer.Add (frame x (start k i)) k (base k a) (decide (i=n)) := by
  have h := Transfer.Active.add f le
  rw [length,show Transfer.amount (low k a) (digits k a)=base k a from
    Transfer.amount.correct (fits small)] at h
  exact h

theorem subtract (f : Live x k a n) (small : a<4^(k+1)) (le : i≤n) :
    let z := frame x (start k i)
    mirrored (Transfer.closing z k) (k+1)+(decide (i=n)).toNat=
      a+4^(k+1)*(Transfer.overflow z k).toNat ∧
    Transfer.overflow z k=flag a i n := by
  have h := (add f small le).subtract (fits small)
  rw [actual small] at h
  exact h

theorem result (f : Live x k a n) (small : a<4^(k+1)) (le : i≤n) :
    frame x (time k i) (Transfer.floorRay k)=flag a i n := by
  rw [time,relay,Ruler.add x _ (8*k),Ruler.add x _ 5930]
  exact (subtract f small le).2

/-- These statements hold at every opening, including those after
    the finite five-state continuation has read its selected bit. -/
theorem arithmetic (m : Nat) (d : Device) (small : a<4^(k+1)) (le : i≤n) :
    let z := front k a m n d (start k i)
    Transfer.opening z k=base k a ∧
    frame z 5911 200=decide (i=n) ∧ Direction.second (frame z 5922)=1-(decide (i=n)).toNat ∧
    mirrored (Transfer.closing z k) (k+1)+(decide (i=n)).toNat=
      a+4^(k+1)*(flag a i n).toNat ∧
    front k a m n d (time k i) (Transfer.floorRay k)=flag a i n := by
  dsimp only
  rw [physical,physical]
  have f := live k a m n d
  obtain ⟨_,e,c,o,_⟩ := add f small le
  have h := subtract f small le
  exact ⟨o,e,c,by rw [←h.2];exact h.1,result f small le⟩

theorem pulse (d : Device) (small : a<4^(k+1)) (le : m≤n) (t : Nat) :
    detector.fires (run (board k a m n d) t) ↔
      t=Receiver.date (time k m) d ∧ d.action (Receiver.result (flag a m n))=0 := by
  rw [board,(good k a m n d le).pulse,result (live k a m n d) small le]

theorem accepted (b : Bool) : accept.action (Receiver.result b)=0 ↔ b=true := by
  cases b <;> decide +kernel

theorem alarm (small : a<4^(k+1)) (le : m≤n) (t : Nat) :
    detector.fires (run (board k a m n accept) t) ↔
      t=date k m ∧ m=n ∧ a=0 := by
  rw [pulse _ small le,accepted,flag,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  rfl

def width (a : Nat) := a.log2/2

theorem width_ok (a : Nat) : a<4^(width a+1) := by
  rw [show 4=2^2 by decide,← Nat.pow_mul]
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (by unfold width;omega))

theorem joint_zero (a n t : Nat) :
    detector.fires (run (board (width a) a 0 n accept) t) ↔
      t=date (width a) 0 ∧ n=0 ∧ a=0 := by
  rw [alarm (width_ok a) (Nat.zero_le n),eq_comm (a:=0) (b:=n)]

end Rule30.Two.Feedback.Five.Joint
