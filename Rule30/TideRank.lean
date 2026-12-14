import Rule30.TideFront
import Rule30.TideCheck

/-!
Meaning of the packed search trees. A prefix constrains the next row
only as far as Rule 30's light cone permits. No unrecorded cell is
assumed to vanish.
-/
namespace Rule30.Tide.Rating

def Fits (x : Row) (i : Int) (w v : Nat) :=
  ∀ k, k<w → x (i+↑k)=v.testBit k

def lookup (x : Row) : Nat → Nat → Int → Nat
  | 0,a,_ => value a
  | d+1,a,i =>
    let z := child a
    if z=0 then value a else lookup x d (z+(x i).toNat) (i+1)

def score (x : Row) (t : Nat) (i : Int) := lookup x depth (phase t i) (i+1)

variable {t w v d a : Nat} {i j : Int} {x : Row}

theorem Fits.drop (h : Fits x i w v) (n : Nat) :
    Fits x (i+↑n) (w-n) (v >>> n) := by
  intro k l
  rw [Nat.testBit_shiftRight,← h _ (by omega),show i+↑n+↑k=i+↑(n+k:Nat) by omega]

theorem Fits.extend (h : Fits x i w v) :
    Fits x i (w+1) (extend v w (x (i+↑w))) := by
  intro k l
  rw [Rating.extend,Nat.testBit_or,Nat.testBit_mod_two_pow,Nat.testBit_shiftLeft]
  by_cases f : k=w
  · subst k
    simp
    cases x (i+↑w) <;> rfl
  simp [show k<w by omega, show ¬k≥w by omega,h k (by omega)]

theorem Fits.bound (h : Fits x i w v) (d a : Nat) :
    lookup x d a i ≤ cap d a w v := by
  induction d generalizing a i w v with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [lookup,cap]
    split
    next h => exact Nat.le_refl _
    next nz =>
      split
      next cut =>
        have q : Fits x (i+1) 0 0 := by intro k e;omega
        cases e : x i
        · exact Nat.le_trans (ih q (child a)) (Nat.le_max_left ..)
        exact Nat.le_trans (ih q (child a+1)) (Nat.le_max_right ..)
      next long =>
        have b := h 0 (by omega)
        simp only [Int.natCast_zero,Int.add_zero] at b
        rw [b]
        exact ih (h.drop 1) _

private theorem ceiling (u : Fin 42) : cap depth u.val 0 0 ≤ 171 := by
  set_option maxHeartbeats 2400000 in
    decide +revert +kernel

theorem bound (x : Row) (t : Nat) (i : Int) : score x t i≤171 := by
  have h : Fits x (i+1) 0 0 := by intro k e;omega
  exact Nat.le_trans (h.bound depth _) (ceiling ⟨_,small t i⟩)

theorem push0 (b : Bool) (x : Nat) : (push b x).testBit 0=b := by
  cases b <;> simp [push,Nat.testBit_or,Nat.testBit_shiftLeft]

theorem push1 (b : Bool) (x i : Nat) : (push b x).testBit (i+1)=x.testBit i := by
  cases b <;> simp [push,Nat.testBit_or,Nat.testBit_shiftLeft]
  rw [Nat.testBit_lt_two_pow (show 1 < 2^(i+1) by
    have q : i+1<2^(i+1) := Nat.lt_two_pow_self
    omega)]
  simp

end Rule30.Tide.Rating
