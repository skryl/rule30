import Rule30.SparseTagClock

/-!
Count the signs before pair expansion. The total number of ordered
pairs, including pairs from the literal tests, is quadratic in the
raw tape length at most. This also bounds the required frame budget.
-/
namespace Rule30.SparseTag.Preview

open Rule30.Rotor.Front.Pair.Compass.Bell.Aperture.Digits.Reflect

def total (rs : Records) := (rs.flatMap id).length

theorem addSize (xs ys : Records) : total (xs++ys)=total xs+total ys := by
  simp [total]

theorem tableSize (rs : Records) : (tables rs).length≤total rs*total rs := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons x rs ih =>
    rw [show tables (x::rs)=square x++tables rs from rfl,List.length_append,
      square,HiddenTile.Balance.pairSize,
      show total (x::rs)=x.length+total rs by simp [total],
      Nat.add_mul,Nat.mul_add,Nat.mul_add]
    omega

theorem literals (x : Bits) : total (tests x)=2*x.length := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
    simp only [total,tests,List.map_cons,List.flatMap_cons,id_eq,List.length_append,
      List.length_cons,List.length_nil] at *
    omega

theorem routeSize (x u : Bits) : (guide x u).length=u.length+x.length := by
  have t := routing_size x
  simp only [routed,List.length_cons] at t
  rw [guide,List.length_append]
  split <;> simp <;> omega

theorem mapped (xs : Records) : total (xs.map routed)=(book xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total,List.map_cons,List.flatMap_cons,List.length_append,id_eq,routing_size,
      book,closed,letters,List.length_map,List.length_cons,List.length_nil] at *
    omega

theorem fieldBound (low : Bool) (xs : Records) (y : Bits) :
    total (fields low (xs,y))≤2*(book xs++letters y).length+1 := by
  cases xs with
  | nil => simp [fields,total]
  | cons x xs =>
    rw [fields,show total (wrap low x y::xs.map routed)=
        (wrap low x y).length+total (xs.map routed) by simp [total],mapped,
      wrap,routeSize,List.length_append,List.length_append,routing_size,
      show book (x::xs)=closed x++book xs from rfl]
    cases low <;> simp only [closed,letters,List.length_append,List.length_cons,
      List.length_nil,List.length_map,if_true,if_false,Bool.false_eq_true] <;> omega

theorem flagBound (q : Phase) (xs : Line) : (read q xs).flags.length≤xs.length := by
  have e : ∀ i x, (block i x).flags.length≤1 := by
    intro i x
    cases x with
    | none => revert i; decide +kernel
    | some b => cases b <;> revert i <;> decide +kernel
  induction xs generalizing q with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [read,List.length_append,List.length_cons]
    have := ih (flip q)
    have := e q x
    omega

theorem moreSize (q : Phase) (xs : Line) : total (more q xs)≤2*xs.length+1 := by
  unfold more
  split
  · have e := fieldBound (q.val==0) (pieces xs).1 (pieces xs).2
    rw [regroup] at e
    exact e
  rw [literals]
  have := flagBound q xs
  omega

theorem dataSize (w : Bits) :
    (data w).length≤(4*w.length+1)*(4*w.length+1) := by
  have a := moreSize (scan 0 w).phase (scan 0 w).queue
  have e := size 0 w
  have t : total (questions w)≤4*w.length+1 := by
    simp only [questions,addSize,literals]
    omega
  exact Nat.le_trans (tableSize _) (Nat.mul_le_mul t t)

def bound (m : Nat) :=
  256*max ((4*m+1)*(4*m+1)) ((m+1+3*deadline m)/256+1)+8

theorem boundSize (w : Bits) {m : Nat} (h : w.length≤m) : capacity w≤bound m := by
  have a := dataSize w
  have b := Nat.mul_le_mul (show 4*w.length+1≤4*m+1 by omega)
    (show 4*w.length+1≤4*m+1 by omega)
  have l : deadline w.length≤deadline m := by
    have f := Nat.mul_le_mul (Nat.add_le_add_right (logLe h) 1)
      (Nat.mul_le_mul_left 7 h)
    unfold deadline extra
    omega
  have v := (fit (need w)).2.2
  unfold capacity need bound at *
  omega

theorem roomAt (w : Bits) (d : Nat) : capacity w≤bound (stage w d).cells.length := by
  apply boundSize
  rw [width,cells]
  have p := Nat.mul_le_mul_right (max 1 w.length)
    (show 1≤7^d from Nat.pow_pos (by decide))
  rw [Nat.one_mul] at p
  omega

end Rule30.SparseTag.Preview
