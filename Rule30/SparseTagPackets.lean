import Rule30.SparseTagSigns
import Rule30.HiddenTileFirst

/-!
A single stationary minority detector can OR the tests for an
arbitrary list of sign words. For one word, count all ordered
pairs of opposite signs. Twice this count never exceeds the
number of pairs, and equality holds just for a balanced word.
The physical input is the concatenation of these pair tables.
-/
namespace Rule30.SparseTag

open HiddenTile.Balance (pairs pairCount pairSize belowHalf minority detector)

theorem counts (x : Bits) : x.count true+x.count false=x.length := by
  induction x with
  | nil => rfl
  | cons a x ih => cases a <;> simp [List.count_cons] <;> omega

theorem area (a b : Nat) : 2*(a*b+b*a)≤(a+b)*(a+b) := by
  have aux (u v : Nat) :
      2*(u*(u+v)+(u+v)*u)≤(u+(u+v))*(u+(u+v)) := by
    simp only [Nat.mul_add,Nat.add_mul]
    omega
  by_cases h : a≤b
  · have s := aux a (b-a)
    rwa [Nat.add_sub_of_le h] at s
  have s := aux b (a-b)
  rw [Nat.add_sub_of_le (show b≤a by omega),Nat.add_comm (b*a),Nat.add_comm b a] at s
  exact s

def square (x : Bits) := pairs x x

theorem bound (x : Bits) : 2*(square x).count true≤(square x).length := by
  rw [square,pairCount,pairSize]
  have f := area (x.length-x.count true) (x.count true)
  rw [Nat.sub_add_cancel (List.count_le_length)] at f
  exact f


theorem strict (x : Bits) : 2*(square x).count true<(square x).length ↔ value x≠0 := by
  have h := counts x
  have e : detector.eventually (belowHalf.row (square x)) ↔ 2*x.count true≠x.length :=
    HiddenTile.Balance.unequal x
  rw [minority] at e
  rw [e,value]
  omega

def tables (rs : Records) := rs.flatMap square

theorem limit (rs : Records) : 2*(tables rs).count true≤(tables rs).length := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons x rs ih =>
    have s := bound x
    rw [show tables (x::rs)=square x++tables rs from rfl,List.count_append,List.length_append]
    omega

theorem any (rs : Records) : 2*(tables rs).count true<(tables rs).length ↔ ¬balanced rs := by
  induction rs with
  | nil => simp [tables,balanced]
  | cons x rs ih =>
    have s := bound x
    have t := limit rs
    have h := strict x
    rw [show tables (x::rs)=square x++tables rs from rfl,List.count_append,List.length_append,
        show balanced (x::rs)↔value x=0 ∧ balanced rs from List.forall_mem_cons]
    by_cases a : balanced rs <;> simp [a] at ih ⊢ <;> omega

end Rule30.SparseTag
