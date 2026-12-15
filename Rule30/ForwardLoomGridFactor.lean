import Rule30.ForwardLoomGridGap

/-! One period per middle word. Multiply by a common odd product
to make the rational factors refStart / diag exact integers. -/
namespace Rule30.ForwardLoom.Grid
open Rotor.Front.Pair.Compass.Queue.Fast (digit)
open Lens (factor)

def product (n : Nat) : Nat → Nat
  | 0 => diag n 0
  | i+1 => product n i*diag n (i+1)
def mass (n : Nat) := (product n n)^4
def portion (n i : Nat) := mass n/diag n i
def adjust (n i : Nat) := portion n i*refStart n i
def correction (n i : Nat) := adjust n i/16

variable (n : Nat) {i k : Nat}

theorem oddProd (k : Nat) : product n k%2=1 := by
  induction k with
  | zero => exact digit 0 _
  | succ k ih =>
    have d : diag n (k+1)%2=1 := digit 0 _
    rw [product,Nat.mul_mod,ih,d]

theorem fourth {a : Nat} (h : a%2=1) : a^4%16=1 := by
  rw [Nat.pow_succ,Nat.mul_mod,Nat.pow_succ,Nat.mul_mod (a^2),Nat.pow_succ,Nat.mul_mod (a^1),Nat.pow_one]
  have r : a%16=1 ∨ a%16=3 ∨ a%16=5 ∨ a%16=7 ∨ a%16=9 ∨ a%16=11 ∨
      a%16=13 ∨ a%16=15 := by omega
  rcases r with r|r|r|r|r|r|r|r <;> rw [r] <;> decide

theorem commonMass : mass n%16=1 := fourth (oddProd n n)

theorem divides (h : i≤k) : diag n i∣product n k := by
  induction k with
  | zero => rw [show i=0 by omega,product];exact Nat.dvd_refl _
  | succ k ih =>
    rw [product]
    rcases Nat.lt_or_eq_of_le h with l|l
    · exact Nat.dvd_mul_right_of_dvd (ih (by omega)) _
    rw [l];exact Nat.dvd_mul_left ..

theorem complete (h : i≤n) : portion n i*diag n i=mass n := by
  have a : diag n i∣mass n :=
    Nat.dvd_trans (divides n h) (by rw [mass,Nat.pow_succ];exact Nat.dvd_mul_left ..)
  exact Nat.div_mul_cancel a

theorem oddPart (h : i≤n) : portion n i%2=1 := by
  have a := commonMass n
  rw [←complete n h] at a
  have d : diag n i%2=1 := digit 0 _
  have b : portion n i*diag n i%2=1 := by omega
  rw [Nat.mul_mod,d,Nat.mul_one,Nat.mod_mod] at b
  exact b

theorem adjustment (h : i≤n) : Difference (gap n i i) (adjust n i) (mass n) := by
  have u : Difference (gap n i i) (adjust n i) (portion n i*diag n i) :=
    (cut n h h).symm.mul (oddPart n h)
  rwa [complete n h] at u

theorem fits (h : i≤n) : factor (correction n i)=adjust n i := by
  have p := (adjustment n h).mod16 (depth n h i)
  have a := commonMass n
  unfold correction factor;omega

theorem oddAdjust (h : i≤n) : adjust n i%2=1 := by rw [←fits n h,Lens.odd]

theorem reference (h : i≤n) : adjust n i*diag n i=mass n*refStart n i := by
  rw [adjust,Nat.mul_right_comm,complete n h]

end Rule30.ForwardLoom.Grid
