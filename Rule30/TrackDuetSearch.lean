import Rule30.TrackDuetBeacon

namespace Rule30.TrackDuet
open ForwardLoom.B75.Meter
open Rotor.Front.Pair.Compass
open Queue (launch body limit)
open HiddenTile.Ivy.Fifo (Word line config)
set_option Elab.async false
set_option maxHeartbeats 450000

def Tail (x : Row) (E : Nat) := ∀i : Int,↑E<i → x i=false

theorem blank {x : Row} {E : Nat} (l : Tail x E) (D : Dates) (t : Nat) :
    Tail (before x D t) (E+t) := by
  induction t with
  | zero => rw [before,Nat.add_zero];exact l
  | succ t ih =>
    intro i g
    rw [ordinary _ _ _ _ (by omega),Rule30.step,
      ih _ (by omega),ih _ (by omega),ih _ (by omega)];rfl

def difference (x y : Row) (m : Nat) (d : Nat) := x (↑m-↑d) != y (↑m-↑d)

def find (x y : Row) (m : Nat) : Int := ↑m-↑(Odometer.first (difference x y m) (m-6))

theorem found {x y : Row} {m : Nat} (w : 6≤m)
    (l : x 6≠y 6) (p : ∀i : Int,↑m<i → x i=y i) :
    6≤find x y m ∧ Rightmost x y (find x y m) := by
  let z := difference x y m
  let a := Odometer.first z (m-6)
  have q := Odometer.first_spec z (m-6)
  have b : a≤m-6 := q.1
  change 6≤(↑m:Int)-↑a ∧ _
  refine ⟨by omega,?_,?_⟩
  · change x (↑m-↑a)≠y (↑m-↑a)
    intro v
    have f : z a=false := by unfold z difference;rw [v];simp
    have k : a=m-6 := q.2.2 f
    rw [show (↑m:Int)-↑a=6 by omega] at v
    exact l v
  intro i t
  change (↑m:Int)-↑a<i at t
  by_cases e : ↑m<i
  · exact p i e
  have v : z (↑m-i).toNat=false := q.2.1 _ (by omega)
  unfold z difference at v
  rw [show (↑m:Int)-↑(↑m-i).toNat=i by omega] at v
  simpa using v

end Rule30.TrackDuet
