import Rule30.CompassGrowthCounterRaceStrideCompare

/-!
At a raw Y zero the local positive distance to the frame's
origin already contains the transfer amount. No new datum or
positional signal is installed between the two walks.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride

variable {x y i : Nat}

theorem credit (h : 0<i) (b : x+i<y)
    (v : Visit x y (March.collect (y-x) i) (outside x i 0)) :
    Visit x y (March.put (y-x) i) (outside x i 1) := by
  refine v.next (March.debit_step (by omega : i<y-x)) .right 1 ?_ ?_ (.inl (by omega))
  · have g := March.debit (Nat.le_of_lt b)
    simp only [order,issue,March.collect,offset]
    rw [reads _ _ _ (March.tap i-25) _ (by dsimp [outside,March.tap];omega),
      show March.tap i-25+25=March.tap i by omega]
    simp only [outside,Nat.add_zero]
    rw [g,decide_eq_false (Nat.ne_of_lt b)]
    rfl
  simp [Check.go,age,carry,travel,speed,outside]

theorem pay (h : 0<i) (b : x+i<y)
    (v : Visit x y (March.put (y-x) i) (outside x i 1)) :
    Visit x y (March.collect (y-x) (i+1)) (outside x (i+1) 0) := by
  refine v.next (March.put_step _ _) .right 285 ?_ ?_ (.inl (by omega))
  · simp only [order,issue,March.put,offset]
    rw [reads _ _ _ (March.tap i+1-25) _ (by dsimp [outside,March.tap];omega),
      show March.tap i+1-25+25=March.tap i+1 by omega]
    simp only [outside]
    rw [March.credit b]
    rfl
  dsimp [Check.go,age,carry,travel,speed,outside,March.scan]
  simp only [Check.mk.injEq,and_true]
  omega

theorem collecting (h : x<y) (a : 0<i) (b : i≤y-x) :
    Visit x y (March.collect (y-x) i) (outside x i 0) := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases e : i=0
    · subst i;exact leading h
    exact pay (by omega) (by omega) (credit (by omega) (by omega) (ih (by omega) (by omega)))

def transfer (x q : Nat) : Check :=
  ⟨March.testX x+2+286*q,2+286*q,1144*(q:Int),false⟩

theorem crossing (h : x<y) :
    Visit x y (March.westAt true (y-x) 0) (transfer x (y-x)) := by
  have v := collecting h (by omega) (Nat.le_refl _)
  refine v.next (March.beginWest _) .right 25 ?_ ?_ (.inl h)
  · simp only [order,issue,March.collect,offset]
    rw [reads _ _ _ (March.tap (y-x)-25) _ (by dsimp [outside,March.tap];omega),
      show March.tap (y-x)-25+25=March.tap (y-x) by omega]
    simp only [outside,Nat.add_zero]
    rw [March.debit (by omega : x+(y-x)≤y),decide_eq_true (by omega : x+(y-x)=y)]
    rfl
  dsimp [Check.go,age,carry,travel,speed,transfer,outside,March.scan,March.testX]
  simp only [Check.mk.injEq,and_true]
  omega

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride
