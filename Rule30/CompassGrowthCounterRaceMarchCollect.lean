import Rule30.CompassGrowthCounterRaceMarchCompare

/-!
After the first credit the reader takes every Y test from
the moving ray. The final raw Y zero starts a 23-tick
departure. No remainder value is communicated to the walker.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.March

variable {x y i : Nat}

theorem scanRead (h : 0<i) (l : x+i<y) :
    Follows .collect (outward (offset i)) (run (physical x y) (scan x i))
      .put (outward (offset i+1)) 1 := by
  refine ⟨.none,.east,?_,by rw [unchanged,out]⟩
  have g : (outward (offset i)).reader+23=tap i := by dsimp [outward,offset,tap];omega
  simp [issue,route,raw,g,debit (Nat.le_of_lt l),Nat.ne_of_lt l]

theorem scanPay (h : 0<i) (l : x+i<y) :
    Follows .put (outward (offset i+1)) (run (physical x y) (scan x i+1))
      .collect (outward (offset (i+1))) 285 := by
  refine ⟨.none,.east,?_,?_⟩
  · have g : (outward (offset i+1)).reader+23=tap i+1 := by dsimp [outward,offset,tap];omega
    simp [issue,route,raw,g,credit l]
  rw [unchanged,out,show offset i+1+285=offset (i+1) by unfold offset;omega]

theorem scanEnd (l : x<y) :
    Follows .collect (outward (offset (y-x))) (run (physical x y) (scan x (y-x)))
      (.west true) (west true (y-x) 0) 23 := by
  refine ⟨.none,.east,?_,?_⟩
  · have g : (outward (offset (y-x))).reader+23=tap (y-x) := by dsimp [outward,offset,tap];omega
    simp [issue,route,raw,g,debit (by omega : x+(y-x)≤y),Nat.add_sub_of_le (Nat.le_of_lt l)]
  rw [unchanged,out,show offset (y-x)+23=286*(y-x) by unfold offset;omega,turn]

theorem advanceCollect (h : 0<i) (l : x+i≤y) :
    Advances (collect (y-x) i) (outward (offset i)) (run (physical x y) (scan x i)) := by
  have b : x<y := by omega
  unfold Advances
  by_cases e : i=y-x
  · subst i
    rw [beginWest]
    refine ⟨23,_,scanEnd b,?_,fun u _ g => later (never b) _ ⟨u,g⟩⟩
    rw [←run_add,show scan x (y-x)+23=testX x+286*(y-x) by unfold scan testX;omega]
    exact At.west (i:=0) (firstWest b) h (Nat.zero_le _)
  rw [debit_step (by omega : i<y-x)]
  refine ⟨1,_,scanRead h (by omega),?_,fun u _ g => later (never b) _ ⟨u,g⟩⟩
  rw [←run_add]
  exact .put h (by omega)

theorem advancePut (h : 0<i) (l : x+i<y) :
    Advances (put (y-x) i) (outward (offset i+1)) (run (physical x y) (scan x i+1)) := by
  rw [Advances,put_step]
  refine ⟨285,_,scanPay h l,?_,fun u _ g => later (never (by omega : x<y)) _ ⟨u,g⟩⟩
  rw [←run_add,show scan x i+1+285=scan x (i+1) by unfold scan;omega]
  exact .collect (by omega) (by omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.March
