import Rule30.HiddenTileBalanceCode

/-!
A threshold test for unequal populations. The encoder lays out one
packet for every ordered pair of input positions. The choice of the
two packets depends on the XOR of those two bits. This costs
quadratic space and needs no preliminary population count.
-/
namespace Rule30.HiddenTile.Balance

def pairs (u v : List Bool) := u.flatMap fun a => v.map fun b => a ^^ b

def nonzero : Encoding where
  left := belowHalf.left
  right := belowHalf.right
  start := fun w => belowHalf.start (pairs w w)
  data := fun w => belowHalf.data (pairs w w)

theorem pairSize (u v : List Bool) : (pairs u v).length=u.length*v.length := by
  induction u with
  | nil => simp [pairs]
  | cons b u ih =>
    unfold pairs at *
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.add_mul]
    omega

theorem opposite (w : List Bool) :
    (w.map (fun b => true ^^ b)).count true=w.length-w.count true := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have z := List.count_le_length (a:=true) (l:=w)
    rw [List.map_cons,List.count_cons,ih,List.length_cons,List.count_cons]
    cases b <;> simp <;> omega

theorem pairCount (u v : List Bool) : (pairs u v).count true=
    (u.length-u.count true)*v.count true + u.count true*(v.length-v.count true) := by
  induction u with
  | nil => simp [pairs]
  | cons b u ih =>
    have g := List.count_le_length (a:=true) (l:=u)
    unfold pairs at *
    rw [List.flatMap_cons,List.count_append,ih,List.length_cons,List.count_cons]
    cases b
    · simp
      rw [show u.length+1-u.count true=u.length-u.count true+1 by omega,Nat.add_mul]
      omega
    rw [opposite]
    simp only [beq_self_eq_true,if_true,Nat.add_sub_add_right,Nat.add_mul,Nat.one_mul]
    omega

theorem square (a d : Nat) :
    2*(a*(a+d)+(a+d)*a)<(a+(a+d))*(a+(a+d)) ↔ a≠a+d := by
  by_cases h : d=0
  · subst d
    simp only [Nat.add_zero,Nat.mul_add,Nat.add_mul]
    omega
  have z : 0<d*d := Nat.mul_pos (by omega) (by omega)
  simp only [Nat.mul_add,Nat.add_mul]
  omega

theorem compare (a b : Nat) :
    2*(a*b+b*a)<(a+b)*(a+b) ↔ a≠b := by
  by_cases h : a≤b
  · have z := square a (b-a)
    rwa [Nat.add_sub_of_le h] at z
  have z := square b (a-b)
  rw [Nat.add_sub_of_le (by omega : b≤a),Nat.add_comm (b*a),Nat.add_comm b a,ne_comm] at z
  exact z

theorem unequal (w : List Bool) :
    detector.eventually (nonzero.row w) ↔ 2*w.count true≠w.length := by
  change detector.eventually (belowHalf.row (pairs w w)) ↔ _
  rw [minority,pairCount,pairSize]
  have h := compare (w.length-w.count true) (w.count true)
  have g := List.count_le_length (a:=true) (l:=w)
  rw [Nat.sub_add_cancel g] at h
  rw [h]
  omega

end Rule30.HiddenTile.Balance
