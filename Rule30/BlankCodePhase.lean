import Rule30.BlankCodeGaps

/-!
A fixed gap h and every odd multiple of h share the same eventual
first disagreement. All sufficiently late legal readings therefore
occupy one residue class modulo any prescribed power of two.
-/
namespace Rule30.BlankCode

variable {m n t : Nat} {w x y : Row} {b d : Int}

variable {h u : Nat} {j : Int}

theorem Switch.earlier (s : Switch x h t j) (late : t≤u) (k : Nat)
    (i : Int) (l : i<j) : rim x u i=rim x (u+h*k) i := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,←Nat.add_assoc,←s.past _ (by omega) i l]
    exact ih

theorem Switch.flip (s : Switch x h t j) (late : t≤u) :
    rim x (u+h) j=(!rim x u j) := by
  have a := s.changes u late
  cases l : rim x u j <;> cases r : rim x (u+h) j <;> simp_all

theorem Switch.double (s : Switch x h t j) (late : t≤u) :
    rim x (u+h*2) j=rim x u j := by
  rw [Nat.mul_two,←Nat.add_assoc,s.flip (by omega),s.flip late,Bool.not_not]

theorem Switch.even (s : Switch x h t j) (late : t≤u) (k : Nat) :
    rim x (u+h*(2*k)) j=rim x u j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [←Nat.mul_assoc,Nat.mul_succ,←Nat.add_assoc,s.double (by omega),Nat.mul_assoc,ih]

theorem Switch.odd (s : Switch x h t j) (late : t≤u) (k : Nat) :
    rim x u j≠rim x (u+h*(2*k+1)) j := by
  rw [Nat.mul_succ,←Nat.add_assoc,s.flip (by omega),s.even late]
  cases rim x u j <;> decide

end Rule30.BlankCode
