import Rule30.CompassGrowthCounterRaceStrideVisit

/-!
The old stationary comparison is unchanged. On the zero of X
one westward tick starts the sliding frame and places the
reader exactly four cells west of the first credit bit.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride

variable {x y i : Nat}

theorem checked (v : Visit x y (March.down x y i) (waiting (March.testY i)))
    (a : i≤x) (b : i<y) :
    Visit x y (March.second x y i) (waiting (March.testX i)) := by
  refine v.next (March.paidY x b) .dock 27 ?_ ?_ (.inr ?_)
  · change route .checkY false false (run (March.physical x y) (March.testY i) 2)=_
    rw [March.y_sample a (Nat.le_of_lt b),decide_eq_true (Nat.ne_of_lt b)]
    rfl
  · simp [Check.go,waiting,age,travel,carry,speed,March.testY,March.testX,Nat.add_assoc]
  dsimp [waiting,March.testY,March.testX]
  omega

theorem paired (a : i≤x) (b : i≤y) :
    Visit x y (March.down x y i) (waiting (March.testY i)) := by
  induction i with
  | zero => exact begins _ _
  | succ i ih =>
    have g := checked (ih (by omega) (by omega)) (by omega) (by omega)
    have l : i<x := by omega
    refine g.next (March.paidX y l) .dock 831 ?_ ?_ (.inr ?_)
    · change route .checkX false false (run (March.physical x y) (March.testX i) 4)=_
      rw [March.x_sample (Nat.le_of_lt l) (by omega),decide_eq_true (Nat.ne_of_lt l)]
      rfl
    · simp [Check.go,waiting,age,travel,carry,speed,March.testY,March.testX,Nat.mul_add,Nat.add_assoc]
    dsimp [waiting,March.testY]
    omega

theorem halting (h : y≤x) :
    Visit x y (March.halt (x-y)) (waiting (March.testY y+1)) := by
  refine (paired h (Nat.le_refl _)).next (March.stopY x y) .dock 1 ?_ rfl (.inr (by simp [waiting]))
  change route .checkY false false (run (March.physical x y) (March.testY y) 2)=_
  rw [March.y_sample h (Nat.le_refl _),decide_eq_false (by simp)]
  rfl

def initial (x : Nat) : Check := ⟨March.testX x+1,1,-4,false⟩

theorem trigger (h : x<y) : Visit x y (March.unit (y-x)) (initial x) := by
  have v := checked (paired (Nat.le_refl _) (Nat.le_of_lt h)) (Nat.le_refl _) h
  refine v.next (March.endX x y) .left 1 ?_ rfl (.inl h)
  change route .checkX false false (run (March.physical x y) (March.testX x) 4)=_
  rw [March.x_sample (Nat.le_refl _) h,decide_eq_false (by simp)]
  rfl

def outside (x i n : Nat) : Check :=
  ⟨March.scan x i+n,286*i-23+n,1144*(i:Int)-100+4*↑n,false⟩

theorem leading (h : x<y) :
    Visit x y (March.collect (y-x) 1) (outside x 1 0) := by
  refine (trigger h).next (March.firstPut _) .right 262 ?_ ?_ (.inl h)
  · change route .firstPut false false (run (March.physical x y) (March.testX x+1) 3)=_
    rw [March.first_credit h]
    rfl
  simp [initial,Check.go,age,carry,travel,speed,outside,March.testX,March.scan,Nat.add_assoc]

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride
