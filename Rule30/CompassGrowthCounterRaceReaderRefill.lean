import Rule30.CompassGrowthCounterRaceReaderCompare

/-!
On the way back, all successful DEC X and INC Y pairs take 143
ticks. The final zero also takes 143 ticks to the first drain
of the newly rebuilt Y.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Reader

variable {p s m y i : Nat} {z : Row}

theorem reload (a : Refill p s m y z) (u : alignment m) (b : i≤y/13) :
    Took (back p (y/13) i).pc (run z (tickAt p s (refill m y+13*i)))
      (Two.step (program p) (back p (y/13) i)) := by
  have g := refill_read a b
  rw [chooseRefill a b,fromRefill,g]
  simp only [Took,dispatch,back,route,sense,g]
  by_cases e : i=y/13
  · subst i
    simp only [decide_eq_true rfl,if_pos rfl]
    refine ⟨143,rfl,?_⟩
    have w := divide a u
    apply across a w
    · have f := a.roomFor a.bound
      have h := w.roomFor (Nat.le_refl _)
      unfold tickAt gap restart finish visit lastX at *
      omega
    exact .down w 0 (Nat.zero_le _)
  simp only [decide_eq_false e,Bool.false_eq_true,if_false]
  refine ⟨1,rfl,?_⟩
  apply inside a
  · have := room a (i:=refill m y+13*i) (by omega) (by unfold lastX;omega)
    omega
  exact .upY a u i (by omega)

theorem upY (a : Refill p s m y z) (u : alignment m) (b : i<y/13) :
    Took (give p (y/13) i).pc (run z (tickAt p s (refill m y+13*i)+1))
      (Two.step (program p) (give p (y/13) i)) := by
  rw [give_step]
  refine ⟨142,rfl,?_⟩
  apply inside a
  · have f := a.roomFor (i:=refill m y+13*i) (by omega)
    unfold tickAt gap finish visit lastX at *
    omega
  rw [show tickAt p s (refill m y+13*i)+1+142=tickAt p s (refill m y+13*(i+1)) by
    rw [show refill m y+13*(i+1)=refill m y+13*i+13 by omega,schedule a (i:=refill m y+13*i) (by omega) 13]]
  exact .reload a u (i+1) (by omega)

theorem upX (a : Drain p s m y z) (b : i<y) (h : (i+1)%13=0) :
    Took (extra p y i).pc (run z (tickAt p s (m+i)+1)) (Two.step (program p) (extra p y i)) := by
  rw [extra_step _ _ _ h]
  refine ⟨10,?_,?_⟩
  · have g : phase (i+1)=phase 0 := Fin.ext h
    simp [extra,dispatch,route,drain,g]
  apply inside a
  · have := room a (i:=m+i) (by omega) (by omega)
    omega
  rw [show tickAt p s (m+i)+1+10=tickAt p s (m+(i+1)) by
    rw [←Nat.add_assoc m i 1,schedule a (i:=m+i) (by omega) 1]]
  exact .down a (i+1) (by omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Reader
