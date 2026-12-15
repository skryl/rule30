import Rule30.WatchHeadCanalDilationActive

/-! More high modes mean a later actual command, a later contact,
and a later loss by exactly the same number of ordinary ticks. -/
namespace Rule30.SparseTag.Square.Dilation
open Rotor.Front.Pair.Compass.Queue (launch formula bounded)
open Rotor.Front.Pair.Compass.Queue renaming body → digit
set_option maxRecDepth 4500

private theorem lower (w : Bits) : 2^(3*w.length)≤2*digit w+1 := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons p w ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.pow_add,show 2^3=8 from rfl,digit];omega

private theorem compare (v w : Bits) (e : v.length=w.length) (r s : Nat) (h : r<s) :
    2^r*launch 0 v<2^s*launch 0 w := by
  have a := bounded v
  rw [e] at a
  have b := lower w
  have g := Nat.mul_le_mul_right (launch 0 w)
    (Nat.pow_le_pow_right (by decide : 0<2) (show r+1≤s by omega))
  rw [Nat.pow_succ,Nat.mul_assoc] at g
  apply Nat.lt_of_lt_of_le _ g
  apply Nat.mul_lt_mul_of_pos_left _ (Nat.two_pow_pos _)
  rw [formula,formula,Nat.pow_zero,Nat.one_mul,Nat.one_mul];omega

theorem dates (n : Nat) (xs ys : Bits) (e : xs.length=ys.length)
    (h : Bars.highs xs<Bars.highs ys) :
    command n xs<command n ys ∧ contact n xs<contact n ys ∧ stamp n xs<stamp n ys := by
  have d : Pivot.domain n (intact n) := .inl (.inl rfl)
  have a := levels xs
  have b := levels ys
  have l : order ys<order xs := by rw [orderEq,orderEq];omega
  have f := compare (raw ys (intact n)) (raw xs (intact n)) (by
    rw [length n ys _ d,length n xs _ d,e]) _ _ l
  rw [←factor,←factor,←balance n ys _ d,←balance n xs _ d,e] at f
  have j := headTime n xs
  have k := lossShift n xs
  rw [e,←headTime n ys] at j
  rw [e,←lossShift n ys] at k
  refine ⟨(different n xs ys e h).1,?_⟩
  unfold offset at j k;omega

end Rule30.SparseTag.Square.Dilation
