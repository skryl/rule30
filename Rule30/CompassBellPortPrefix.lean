import Rule30.CompassBellPortLane

/-!
Once placed, a bit and all cells above it are left alone by the
rest of the compiler. The return period through any n-bit prefix
divides the original period times 4^n.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Port.Lane

variable {c : Lane}

theorem put_above (c : Lane) (b : Bool) (i : Int) (hi : c.a≤i) :
    (c.put b).x i=c.x i := by
  have u := (slot_range c).2
  rw [put,store]
  dsimp only
  rw [if_neg (by omega),slot_row]

theorem put_range (c : Lane) (b : Bool) :
    c.a-3≤(c.put b).a ∧ (c.put b).a<c.a := by
  have h := slot_range c
  dsimp only [put,store]
  omega

theorem put_bit (c : Lane) (b : Bool) :
    (c.put b).x (c.slot.a-1)=b := by
  simp only [put,store,↓reduceIte]

theorem put_keeps (c : Lane) (b : Bool) (i : Int) (hi : c.slot.a≤i) :
    (c.put b).x i=c.x i := by
  dsimp only [put,store]
  rw [if_neg (by omega),slot_row]

theorem Ready.write (h : c.Ready) (w : List Bool) : (c.write w).Ready := by
  induction w generalizing c with
  | nil => exact h
  | cons b w ih => exact ih (h.put b)

theorem write_range (c : Lane) (w : List Bool) :
    c.a-3*w.length≤(c.write w).a ∧ (c.write w).a≤c.a := by
  induction w generalizing c with
  | nil => simp [Lane.write]
  | cons b w ih =>
    have h := ih (c.put b)
    have e := c.put_range b
    rw [Lane.write,List.length_cons]
    omega

theorem write_above (c : Lane) (w : List Bool) (i : Int) (hi : c.a≤i) :
    (c.write w).x i=c.x i := by
  induction w generalizing c with
  | nil => rfl
  | cons b w ih =>
    have h := (c.put_range b).2
    rw [Lane.write,ih _ (by omega),c.put_above _ _ hi]

theorem write_period (c : Lane) (w : List Bool) :
    (c.write w).p ∣ 4^w.length*c.p := by
  induction w generalizing c with
  | nil => simp [Lane.write]
  | cons b w ih =>
    rw [Lane.write,List.length_cons,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.dvd_trans (ih (c.put b)) (Nat.mul_dvd_mul_left _ c.slot_period)

theorem write_append (c : Lane) (u v : List Bool) :
    c.write (u++v)=(c.write u).write v := by
  induction u generalizing c with
  | nil => rfl
  | cons b u ih => exact ih (c.put b)

end Rule30.Rotor.Front.Pair.Compass.Bell.Port.Lane
