import Rule30.CoarseAligned

/-! Isolate one block of a pair of rows, then a single bit of
the neighboring block. Label propagation gives a stable partition
in the first case and a collision on the east edge in the second. -/
namespace Rule30.Coarse
open Arithmetic (Tape Transform Signal Agree Unitriangular iterate iterate_add)
open BlockTrace (Local Blind SameAt window)
open Controlled (put put_here put_other)

variable {α : Type} {m n p t i j k : Nat} {d : Tape → α} {x y z : Tape}

variable {g : Corner} {s : Int}

def clip (m : Nat) (x : Tape) : Tape := fun i => if i<m then x i else false

theorem agree (m : Nat) (x : Tape) : Agree m (clip m x) x := fun _ h => if_pos h

theorem central (z x : Tape) : window (join z x) 0=x := by
  funext i
  rw [window,join,if_neg (by omega),show (-(0-(i:Int))).toNat=i by omega]

theorem joined (hm : 0<m) (loc : Local m d) (z : Tape) (a : d x=d y) :
    SameAt m d (join z (clip m x)) (join z (clip m y)) 0 := by
  intro k
  by_cases h : k=0
  · rw [h,Int.zero_mul,Int.add_zero,central,central,loc (agree _ _),loc (agree _ _)]
    exact a
  apply loc
  intro i hi
  have e : k*m ≥ (m:Int) ∨ k*m ≤ -(m:Int) := by
    by_cases pos : 0<k
    · left
      simpa using Int.mul_le_mul_of_nonneg_right (show (1:Int) ≤ k by omega)
        (show (0:Int) ≤ m by omega)
    · right
      simpa using Int.mul_le_mul_of_nonneg_right (show k ≤ -1 by omega)
        (show (0:Int) ≤ m by omega)
  unfold window join clip
  split
  · rfl
  rw [if_neg (by omega),if_neg (by omega)]

theorem Determines.stable (h : Determines (left g) m p s d)
    (hm : 0<m) (hp : 0<p) (loc : Local m d) : Stable g m (p*m) d := by
  refine ⟨loc,Nat.mul_pos hp hm,?_⟩
  intro n z x y e
  have c (u : Tape) : d (motion g z (p*m*n) (clip m u))=d (motion g z (p*m*n) u) :=
    loc ((rules _ _ _).preserve (agree _ _))
  rw [←c,←c y]
  exact h.aligned (joined hm loc z e) n

theorem neighbor (loc : Local (m+1) d) (b : Blind d m) (z x : Tape) :
    SameAt (m+1) d (join z x) (join (put z 0 true) x) 0 := by
  have outside (i : Int) (a : i≠1) : join z x i=join (put z 0 true) x i := by
    unfold join
    split
    · rw [put_other (by omega)]
    rfl
  intro k
  by_cases h : k=1
  · rw [h,Int.one_mul,Int.zero_add]
    refine (b _).symm.trans (loc ?_)
    intro i hi
    by_cases e : i=m
    · subst i
      rw [put_here]
      unfold window
      rw [show (↑(m+1):Int)-↑m=1 by omega]
      simp [join]
    rw [put_other e]
    exact outside _ (by omega)
  have e : k*↑(m+1) ≤ (0:Int) ∨ (2:Int)*↑(m+1) ≤ k*↑(m+1) := by
    by_cases l : k≤0
    · exact Or.inl (Int.mul_nonpos_of_nonpos_of_nonneg l (by omega))
    exact Or.inr (Int.mul_le_mul_of_nonneg_right (by omega) (by omega))
  apply loc
  intro i l
  unfold window
  exact outside _ (by omega)

end Rule30.Coarse
