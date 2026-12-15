import Rule30.TwoFiveJointCollision

/-!
The actual geometric zero wire is upstream of both the signed write
and the borrow. A single-site intervention on it realizes the other
decision from the arithmetic collision through the detector, even
when many fresh base-four digits intervene.
-/
namespace Rule30.Two.Feedback.Five.Joint
open Rotor.Front.Pair.Compass.DoubleTape
open Rotor.Front.Pair.Compass.DoubleTape.Receiver.Socket
open Ruler (frame)
open Direction (Timer gateWord)

def test (k m : Nat) := start k m+5911
def other (m n : Nat) := if m=n then m+1 else m
def edit (x : Row) (k m : Nat) := FromRay.change x (test k m) 200

theorem larger (m n : Nat) : m≤other m n := by unfold other;split <;> omega
theorem reverse (m n : Nat) : decide (m=other m n)=(!decide (m=n)) := by
  by_cases q : m=n <;> simp [other,q]

variable {x y : Row} {k a m n b : Nat}

theorem timer (f : Live x k a n) : Timer x (Transfer.scale k*n) false true false := by
  have p := f.1
  rwa [length] at p

theorem entrance (f : Live x k a n) (h : m≤n) :
    Packet.Has (frame (frame x (start k m)) 5910) 184 20
      (gateWord false true false (decide (m=n))) := by
  have p := (Transfer.Active.restore f h).1
  rw [length] at p
  have q := Transfer.entrance p
  have e : Transfer.scale k*(n-m)=0 ↔ m=n := by
    rw [Nat.mul_eq_zero,or_iff_right (Nat.ne_of_gt (Transfer.scale.pos _))]
    omega
  rw [show decide (Transfer.scale k*(n-m)=0)=decide (m=n) from decide_eq_decide.mpr e] at q
  exact fun i hi => (q i hi).symm

theorem previous (f : Live x k a n) (g : Live y k a b) (le : m≤n) (lt : m≤b)
    (same : ∀ i<201, x i=y i) (i : Int) (hi : i<184) :
    frame (frame x (start k m)) 5910 i=frame (frame y (start k m)) 5910 i := by
  have bound (u : Nat) (hu : m≤u) :
      start k m+5909<129280*(Transfer.scale k*u)+5910 := by
    have l := Nat.mul_le_mul_left (Transfer.scale k) hu
    unfold start Transfer.period
    rw [Nat.mul_assoc]
    omega
  rw [←Ruler.add,←Ruler.add,show start k m+5910=start k m+5909+1 by omega,
    Ruler.add x _ 1,Ruler.add y _ 1]
  apply light_cone
  intro j _ top
  rcases Nat.le_total b n with q|q
  · exact Transfer.common (timer f) (timer g) (Nat.mul_le_mul_left _ q) same _
      (bound b lt) j (by omega)
  exact (Transfer.common (timer g) (timer f) (Nat.mul_le_mul_left _ q)
    (fun _ hi => (same _ hi).symm) _ (bound n le) j (by omega)).symm

theorem branch (f : Live x k a n) (g : Live y k a (other m n)) (le : m≤n)
    (same : ∀ i<201, x i=y i) (i : Int) (hi : i<186) :
    frame (edit x k m) 11 i=frame (frame y (start k m)) 5922 i := by
  have b := entrance g (larger m n)
  rw [reverse] at b
  have w := Collision.swap (entrance f le) b (previous f g le (larger m n) same) i hi
  rw [FromRay.change,←Ruler.add,←Ruler.add,←Ruler.add,←Ruler.add] at w
  rw [edit,FromRay.change,←Ruler.add]
  exact w

theorem later (f : Live x k a n) (g : Live y k a (other m n)) (le : m≤n)
    (same : ∀ i<201, x i=y i) (i : Int) (hi : i≤Transfer.floorRay k) :
    frame (edit x k m) (time k m-test k m) i=frame y (time k m) i := by
  rw [show time k m-test k m=11+(8+8*k) by unfold time relay test;omega,
    show time k m=start k m+5922+(8+8*k) by unfold time relay;omega,
    Ruler.add (edit x k m),Ruler.add y _ (8+8*k),Ruler.add y _ 5922]
  apply light_cone
  intro j _ top
  exact branch f g le same j (by unfold Transfer.floorRay at hi;omega)

def intervention (k a m n : Nat) (d : Device) :=
  FromRay.physicalEdit (core k a m n d) (Transfer.floorRay k) (time k m) d (test k m) 200

theorem same (k a m n b : Nat) (d : Device) (i : Int) (hi : i<201) :
    core k a m n d i=core k a m b d i := by
  rw [core,core,clear,clear,if_neg (by rw [shape];omega),if_neg (by rw [shape];omega)]

theorem changed (d : Device) (small : a<4^(k+1)) (le : m≤n) (t : Nat) :
    detector.fires (run (intervention k a m n d) t) ↔
      test k m+t=Receiver.date (time k m) d ∧
      d.action (Receiver.result (flag a m (other m n)))=0 := by
  have p := live k a m n d
  have q := live k a m (other m n) d
  have w := later p q le (same k a m n (other m n) d)
  have g := good k a m n d le
  have u : test k m≤time k m := by unfold test time relay;omega
  have early : -↑(test k m)≤200+↑(test k m)+FromRay.origin (Transfer.floorRay k) (time k m) := by
    unfold FromRay.origin Receiver.site Receiver.slack Receiver.chunks
      Transfer.floorRay time relay test
    omega
  have e (i : Int) (hi : i<Transfer.floorRay k) :=
    (w i (by omega)).trans (safe q p (larger m n) le (same _ _ _ _ _ _) _ hi)
  have r := g.interior u early e t
  rw [show FromRay.change (core k a m n d) (test k m) 200=edit (core k a m n d) k m by rfl,
    w _ (Int.le_refl _),result q small (larger m n)] at r
  exact r

theorem alternative (small : a<4^(k+1)) (le : m≤n) (t : Nat) :
    detector.fires (run (intervention k a m n accept) t) ↔
      test k m+t=date k m ∧ m<n ∧ a=0 := by
  rw [changed _ small le,accepted,flag,reverse,Bool.and_eq_true,Bool.not_eq_true',
    decide_eq_false_iff_not,decide_eq_true_eq]
  exact and_congr Iff.rfl (and_congr (by omega) Iff.rfl)

end Rule30.Two.Feedback.Five.Joint
