import Rule30.CompassGrowthCounterRaceMarchCollect

/-!
One successful western X debit causes two unit increments
of Y. At the meeting the walker receives the only pause
command. It stays for the 13 ticks of the successful zero
test and the first nine ticks of the outward transfer.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.March

variable {f : Bool} {q i : Nat} {z : Row}

theorem western (l : i<units f q) :
    Follows (.west f) (west f q (spent f i)) z (.wy f) (west f q (spent f i+1)) 1 := by
  refine ⟨.none,.west,?_,by rw [unchanged,left]⟩
  simp [issue,route,met,Nat.ne_of_lt l]

theorem westernEnd (f : Bool) (q : Nat) (z : Row) :
    Follows (.west f) (west f q (spent f (units f q))) z .east (east (units f q) 0) 13 := by
  refine ⟨.rest,.hold,by simp [issue,route,met],by rw [total,paused]⟩

theorem westernOne (f : Bool) (q i : Nat) (z : Row) :
    Follows (.wy f) (west f q (spent f i+1)) z (.wy2 f) (west f q (spent f i+2)) 1 :=
  ⟨.none,.west,rfl,by rw [unchanged,left]⟩

theorem span (f : Bool) (i : Nat) : spent f i+2+(cost f-2)=spent f (i+1) := by
  rw [←each]
  cases f <;> unfold cost <;> simp <;> omega

theorem westernTwo (f : Bool) (q i : Nat) (z : Row) :
    Follows (.wy2 f) (west f q (spent f i+2)) z (.west f) (west f q (spent f (i+1))) (cost f-2) :=
  ⟨.none,.west,rfl,by rw [unchanged,left,span]⟩

theorem advanceWest (a : Ready z 2) (h : 0<q) (l : i≤units f q) :
    Advances (westAt f q i) (west f q (spent f i)) (run z (spent f i)) := by
  unfold Advances
  by_cases e : i=units f q
  · subst i
    rw [beginEast]
    refine ⟨13,_,westernEnd _ _ _,?_,fun u _ g => later a.dark _ ⟨u,g⟩⟩
    rw [←run_add,total]
    have g : Ready (run z (572*q+13)) 0 := a.shift (by omega)
    exact At.east (i:=0) g (by unfold units;split <;> omega) (Nat.zero_le _)
  have b : i<units f q := by omega
  rw [decrement b]
  refine ⟨1,_,western b,?_,fun u _ g => later a.dark _ ⟨u,g⟩⟩
  rw [←run_add];exact .wy a h b

theorem advanceOne (a : Ready z 2) (h : 0<q) (l : i<units f q) :
    Advances (wy f q i) (west f q (spent f i+1)) (run z (spent f i+1)) := by
  rw [Advances,grantY]
  refine ⟨1,_,westernOne _ _ _ _,?_,fun u _ g => later a.dark _ ⟨u,g⟩⟩
  rw [←run_add];exact .wy2 a h l

theorem advanceTwo (a : Ready z 2) (h : 0<q) (l : i<units f q) :
    Advances (wy2 f q i) (west f q (spent f i+2)) (run z (spent f i+2)) := by
  rw [Advances,grantY2]
  refine ⟨cost f-2,_,westernTwo _ _ _ _,?_,fun u _ g => later a.dark _ ⟨u,g⟩⟩
  rw [←run_add,span]
  exact .west a h (by omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.March
