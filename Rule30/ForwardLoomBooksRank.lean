import Rule30.ForwardLoomRecordWeights

/-! A signed integer carried across record boundaries. An E adds
a new high part without checking or clearing the previous one. U
and D use the scale of the most recent E. -/
namespace Rule30.SparseTag.Books
open Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect (rank put)

def shift (a : Nat) (z : Int) (b : Bool) := if b then z-a else -↑a-z
def push (a : Nat) (z : Int) (xs : Bits) := xs.foldl (shift a) z

theorem stretch (a : Nat) (z : Int) (xs : Bits) :
    push a (a*z) xs=a*xs.foldl put z := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    have h : shift a (a*z) x=a*put z x := by
      cases x <;> simp [shift,put,Int.mul_sub]
    rw [push,List.foldl_cons,List.foldl_cons,h,←push,ih]

theorem reflect (a : Nat) (u v : Int) (xs : Bits) :
    push a u xs-push a v xs=u-v ∨ push a u xs-push a v xs=v-u := by
  induction xs generalizing u v with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    rw [show push a u (x::xs)=push a (shift a u x) xs from rfl,
      show push a v (x::xs)=push a (shift a v x) xs from rfl]
    have f := ih (shift a u x) (shift a v x)
    cases x <;> simp only [shift,Bool.false_eq_true,if_false,if_true] at * <;> omega

def Small (a : Nat) (z : Int) := -↑a<z ∧ z<a

theorem distinct {a : Nat} {z : Int} (h : Small a z) (xs : Bits) :
    push a (z-a) xs=0 ↔ z=0 ∧ rank xs=0 := by
  have r := reflect a (z-a) (a*(-1)) xs
  rw [stretch,←rank] at r
  unfold Small at h
  constructor
  · intro e
    have t : rank xs=0 := by
      rcases Int.lt_trichotomy (rank xs) 0 with d|d|d
      · have f := Int.mul_le_mul_of_nonneg_left (by omega : rank xs≤ -1)
          (by omega : (0:Int)≤a)
        rw [Int.mul_neg,Int.mul_one] at f
        omega
      · exact d
      have f := Int.mul_le_mul_of_nonneg_left (by omega : 1≤rank xs) (by omega : (0:Int)≤a)
      rw [Int.mul_one] at f
      omega
    rw [t,Int.mul_zero] at r
    exact ⟨by omega,t⟩
  rintro ⟨e,t⟩
  rw [t,Int.mul_zero] at r
  omega

end Rule30.SparseTag.Books
