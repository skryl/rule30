import Rule30.ForwardLoomOffsetParse

/-! Whole launches on different inputs can be ordered by the
combined command index and live tape length. -/
namespace Rule30.SparseTag.Offset
open Rotor.Front.Pair.Compass.Queue (launch formula bounded)
open Rotor.Front.Pair.Compass.Queue renaming body → digit

theorem bounds (i : Nat) (w : Bits) :
    let z := 2^(3*(i+w.length))
    launch (3*i) w≤z ∧ z≤2*launch (3*i) w := by
  have e : 2^(3*w.length)≤2*digit w+1 := by
    induction w with
    | nil => decide
    | cons a w ih =>
      rw [List.length_cons,Nat.mul_succ,Nat.pow_add,show 2^3=8 from rfl,digit]
      omega
  dsimp only
  rw [formula,Nat.mul_add 3 i,Nat.pow_add,Nat.mul_left_comm 2]
  exact ⟨Nat.mul_le_mul_left _ (bounded w),Nat.mul_le_mul_left _ (by omega)⟩

theorem order {x y u v : Bits} {i j s t : Nat}
    (a : launch 0 x+s=launch (3*i) u) (b : launch 0 y+t=launch (3*j) v)
    (l : y.length≤i+u.length) (f : i+u.length<j+v.length) : s<t := by
  have h := (bounds i u).1
  have m := (bounds j v).2
  have g : launch 0 y≤2^(3*(i+u.length)) :=
    Nat.le_trans (bounds 0 y).1 (Nat.pow_le_pow_right (by decide) (by omega))
  have e : 2^(3*(i+u.length)+3)≤2^(3*(j+v.length)) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_add,show 2^3=8 from rfl] at e
  have := Nat.two_pow_pos (3*(i+u.length))
  omega

theorem tapeSize (x : Line) (b : Bool) :
    (Select.payload x b).length=7*(x.length+4) ∧
    (stream (Select.line x b)).length=7*(x.length+4) := by
  have h : (token (some b)).length=7 := by cases b <;> rfl
  rw [Select.payload,Select.rest,List.length_append,lineSize,h,Select.lineEq,lineSize]
  simp only [Books.tail,List.length_append,List.length_cons,List.length_nil,
    show Select.lead.length=2 from rfl]
  omega

theorem alignment (d m n : Nat) :
    Select.index d (central (m+n))=Select.base d (fields m n)+14 ∧
    (central (m+n)).length=(fields m n).length := by
  have h : (central (m+n)).length=(fields m n).length := by
    rw [central,frameCount,sum,frameCount]
  refine ⟨?_,h⟩
  simp only [Select.index,Select.base,Lift.joint,Lift.command,Lift.size,Select.inner,
    List.length_cons,h]

end Rule30.SparseTag.Offset
