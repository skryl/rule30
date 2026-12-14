import Rule30.FourSelect

/-!
The third result is a NAND combined with each digit by XOR wherever
the higher borrow is live. The second result routes one of two bits.
We identify all three physical sources by independent substitutions.
-/
namespace Rule30.Four
open Packet Plan.Packed Stride
open Diamond (Digits borrow)
open Forward (put)
open Diagonal.Packets.Ground (right)

def response (r : Row) (k j : Nat) :=
  right r (clock k+date j-108) (addr k+108)

theorem after_choice (u v : Bool) (p : Digits) (w : Bool) (k j : Nat) (h : j≤4) :
    response (changed u v p w) k j=
      (p k ^^ (decide (low u (select u v w)<j) && borrow p true k)) := by
  let y := select u v w
  have z := Cert.read (p k) (borrow p true k) u y j h
  rw [Cert.test,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq] at z
  have g := window (corrected_orbit u v p w k)
  simp only [Nat.zero_add] at g
  have a := sound g z.1.2 119 (by decide)
  have le : beginAt u y≤date j := by
    have x : beginAt u y≤351 := by cases u <;> cases y <;> decide
    unfold date;split <;> omega
  have ge : 108≤beginAt u y := by rw [delay];omega
  rw [z.1.1,← run_add,show time u (select u v w) k-108+(date j-beginAt u y)=
      clock k+date j-108 by change time u y k-108+_= _;unfold time;omega,
    show index u (select u v w) k-500+↑(date j-beginAt u y:Nat)+↑(119:Nat)=
      addr k+108+↑(clock k+date j-108:Nat) by
      change index u y k-500+_+_=_
      unfold index addr time;omega] at a
  exact a.symm.trans z.2

/-- x and w are values assigned to the sites at ticks 1 and 108.
The first is the complement of the low digit. -/
def steer (u v : Bool) (p : Digits) (x w : Bool) :=
  put (run (put (run (seed u v p) 1) 25 x) 107) (-17) w

theorem steered (u v : Bool) (p : Digits) (x w : Bool) :
    steer u v p x w=changed (!x) v p w := by
  have h := first_choice u v (!x) p
  rw [Bool.not_not] at h
  rw [steer,← h,← run_add]
  rfl

theorem select_two (u v w : Bool) :
    decide (low u (select u v w)<2)=(!(if u then w else v)) := by decide +revert

theorem select_three (u v w : Bool) :
    decide (low u (select u v w)<3)=(!(u && w)) := by decide +revert

theorem feedback (u v : Bool) (p : Digits) (x w : Bool) (k : Nat) :
    let r := steer u v p x w
    let c := borrow p true k
    response r k 0=p k ∧
    response r k 2=(p k ^^ ((!(if x then v else w)) && c)) ∧
    response r k 3=(p k ^^ ((!((!x) && w)) && c)) := by
  dsimp only
  rw [steered,after_choice _ _ _ _ _ _ (by decide),after_choice _ _ _ _ _ _ (by decide),
      after_choice _ _ _ _ _ _ (by decide),select_two,select_three]
  cases x <;> simp

theorem ordinary (u v : Bool) (p : Digits) :
    steer u v p (!u) (v ^^ (!u))=run (seed u v p) 108 := by
  rw [steered,Bool.not_not,changed]
  have h := (written u v p).2
  funext j
  rw [put]
  split
  · rename_i a
    subst j
    exact h.symm
  rfl

theorem gate (u v : Bool) (p : Digits) (k : Nat) :
    right (seed u v p) (clock k+582) (addr k)=
      (p k ^^ ((!(u && v)) && borrow p true k)) := by
  rw [show (582:Nat)=date 3 by decide,high _ _ _ _ _ (by decide),
    show decide (low u v<3)=(!(u && v)) by cases u <;> cases v <;> decide]

end Rule30.Four
