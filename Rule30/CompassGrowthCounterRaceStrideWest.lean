import Rule30.CompassGrowthCounterRaceStridePoints

/-!
Motion toward u = 0 is uniform, including the first shortened
group. The zero test uses only that coordinate and no raw bit
or marker stored in a second unbounded variable.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride

variable {x y q i : Nat} {b : Bool}

theorem west_one (h : x<y) (a : 0<q) (l : i<March.units b q)
    (v : Visit x y (March.westAt b q i) (west x b q i 0)) :
    Visit x y (March.wy b q i) (west x b q i 1) := by
  refine v.next (March.decrement l) .left 1 ?_ (west_step ..) (.inl h)
  simp only [order,issue,March.westAt,route,met a,Nat.ne_of_lt l,decide_false,Bool.false_eq_true,if_false]
  rfl

theorem west_two (h : x<y) (v : Visit x y (March.wy b q i) (west x b q i 1)) :
    Visit x y (March.wy2 b q i) (west x b q i 2) :=
  v.next (March.grantY _ _ _) .left 1 rfl (west_step ..) (.inl h)

theorem west_end (h : x<y) (v : Visit x y (March.wy2 b q i) (west x b q i 2)) :
    Visit x y (March.westAt b q (i+1)) (west x b q (i+1) 0) := by
  refine v.next (March.grantY2 _ _ _) .left (March.cost b-2-shift (first b i)) ?_
    (west_last ..) (.inl h)
  have g : (west x b q (i+1) 0).fresh=false := by simp [west,first]
  rw [g]
  rfl

theorem westVisit (h : x<y) (a : 0<q)
    (v : Visit x y (March.westAt b q 0) (west x b q 0 0)) (l : i≤March.units b q) :
    Visit x y (March.westAt b q i) (west x b q i 0) := by
  induction i with
  | zero => exact v
  | succ i ih =>
    exact west_end h (west_two h (west_one h a (by omega) (ih (by omega))))

theorem eastStart (h : x<y) (a : 0<q)
    (v : Visit x y (March.westAt b q 0) (west x b q 0 0)) :
    Visit x y (March.eastAt (March.units b q) 0) (east x (March.units b q) 0 0) := by
  refine (westVisit h a v (Nat.le_refl _)).next (March.beginEast b q) .right 11 ?_
    (west_turn x b a) (.inl h)
  simp only [order,issue,March.westAt,route,met a,decide_true,if_true]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride
