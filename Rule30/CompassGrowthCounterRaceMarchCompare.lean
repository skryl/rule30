import Rule30.CompassGrowthCounterRaceMarchInvariant

/-!
Initial paired tests. The very first X credit after the X zero
uses the raw write at site 3, one tick after the debit at 4.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.March

variable {x y i : Nat}

theorem moreY (a : i≤x) (b : i<y) :
    Follows .checkY dock (run (physical x y) (testY i)) .checkX dock 27 := by
  refine ⟨.none,.hold,?_,by rw [unchanged,parked]⟩
  have g : dock.reader+2=2 := rfl
  simp [issue,route,raw,g,y_sample a (Nat.le_of_lt b),Nat.ne_of_lt b]

theorem endY (l : y≤x) :
    Follows .checkY dock (run (physical x y) (testY y)) .stop dock 1 := by
  refine ⟨.none,.hold,?_,by rw [unchanged,parked]⟩
  have g : dock.reader+2=2 := rfl
  simp [issue,route,raw,g,y_sample l (Nat.le_refl _)]

theorem moreX (a : i<x) (b : i<y) :
    Follows .checkX dock (run (physical x y) (testX i)) .checkY dock 831 := by
  refine ⟨.none,.hold,?_,by rw [unchanged,parked]⟩
  have g : dock.reader+4=4 := rfl
  simp [issue,route,raw,g,x_sample (Nat.le_of_lt a) b,Nat.ne_of_lt a]

theorem begin (l : x<y) :
    Follows .checkX dock (run (physical x y) (testX x)) .firstPut (outward 1) 1 := by
  refine ⟨.start,.east,?_,released⟩
  have g : dock.reader+4=4 := rfl
  simp [issue,route,raw,g,x_sample (Nat.le_refl _) l]

theorem leading (l : x<y) :
    Follows .firstPut (outward 1) (run (physical x y) (testX x+1))
      .collect (outward (offset 1)) 262 := by
  refine ⟨.none,.east,?_,by rw [unchanged,out];rfl⟩
  have g : (outward 1).reader+2=3 := rfl
  simp [issue,route,raw,g,first_credit l]

theorem advanceY (a : i≤x) (b : i≤y) :
    Advances (down x y i) dock (run (physical x y) (testY i)) := by
  unfold Advances
  by_cases e : i=y
  · subst i
    rw [stopY]
    refine ⟨1,_,endY a,?_,?_⟩
    · rw [←run_add]
      exact .stop ⟨0,(trace a).1⟩
    intro u h
    rw [←run_add]
    exact silent (by omega)
  have l : i<y := by omega
  rw [paidY _ l]
  refine ⟨27,_,moreY a l,?_,?_⟩
  · rw [←run_add,show testY i+27=testX i by unfold testY testX;omega]
    exact .x a l
  intro u h
  rw [←run_add]
  exact silent (by unfold testY;omega)

theorem advanceX (a : i≤x) (b : i<y) :
    Advances (second x y i) dock (run (physical x y) (testX i)) := by
  unfold Advances
  by_cases e : i=x
  · subst i
    rw [endX]
    refine ⟨1,_,begin b,?_,?_⟩
    · rw [←run_add];exact .first b
    exact fun u _ g => later (never b) _ ⟨u,g⟩
  have l : i<x := by omega
  rw [paidX _ l]
  refine ⟨831,_,moreX l b,?_,?_⟩
  · rw [←run_add,show testX i+831=testY (i+1) by unfold testY testX;omega]
    exact .y (by omega) (by omega)
  intro u h
  rw [←run_add]
  exact silent (by unfold testY testX;omega)

theorem advanceFirst (h : x<y) :
    Advances (unit (y-x)) (outward 1) (run (physical x y) (testX x+1)) := by
  rw [Advances,firstPut]
  refine ⟨262,_,leading h,?_,fun u _ g => later (never h) _ ⟨u,g⟩⟩
  rw [←run_add,show testX x+1+262=scan x 1 by unfold testX scan;omega]
  exact .collect (by decide) (by omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.March
