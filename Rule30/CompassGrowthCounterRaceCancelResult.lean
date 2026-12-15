import Rule30.CompassGrowthCounterRaceCancelRead

/-!
Each isolated arrival reports. Simultaneous arrivals suppress
the alarm at every subsequent tick. Suppression is reversible
by changing the X zero pin alone right at contact.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel
open Queue.Flare (lit)
open Stop (detector)

variable {x y t : Nat}

theorem yWins (b : y<x) : Queue.Flare.first (seed x y) (meet y+23) := by
  have g : meet y+23+9≤meet x := by unfold meet base;omega
  have a := arrival (y+1)
  rw [show due (y+1)=meet y+23 by rfl] at a
  exact ⟨(early g).mpr a.1,fun t l f => a.2 t l ((early (by omega)).mp f)⟩

theorem xWins (a : x<y) : Queue.Flare.first (seed x y) (meet x+34) := by
  have h := untouched (Nat.le_refl x) a
  rw [decide_eq_true rfl] at h
  apply Queue.Flare.first.shift (leftOnly h)
  intro i e
  exact safe (Nat.le_of_lt e) (by unfold meet base at *;omega)

theorem caught (x : Nat) : stable (observed x x x) := by
  apply accept
  intro j l
  rw [common (Nat.le_refl _) _ l,decide_eq_true rfl]

theorem silent (x : Nat) : ¬detector.eventually (seed x x) := by
  rintro ⟨t,g⟩
  by_cases h : t≤meet x
  · exact safe h h ((Stop.fires _).mp g)
  exact quiet (caught x) ⟨t-meet x,by rw [observed,←run_add,Nat.add_sub_of_le (by omega)];exact g⟩

theorem verdict (x y : Nat) : detector.eventually (seed x y) ↔ x≠y := by
  constructor
  · rintro h rfl
    exact silent _ h
  intro h
  rcases Nat.lt_or_gt_of_ne h with a|b
  · exact ⟨_,(Stop.fires _).mpr (xWins a).1⟩
  exact ⟨_,(Stop.fires _).mpr (yWins b).1⟩

theorem removeX (l : x≤y) :
    Growth.replace (observed x y x) 6 false=run (upper (y+1)) (meet x) := by
  funext j
  rw [Growth.replace]
  by_cases h : j≤6
  · rw [before _ _ (by unfold head meet base;omega),medium,bottom l (by omega),target,Growth.replace]
    split
    · rename_i e;rw [e];rfl
    rfl
  rw [if_neg (by omega),top (Nat.le_refl _) (by omega)]

theorem restoreY (l : x≤y) :
    Queue.Flare.first (Growth.replace (observed x y x) 6 false) (286*(y-x)+23) := by
  rw [removeX l]
  have a := arrival (y+1)
  rw [show due (y+1)=meet x+(286*(y-x)+23) by unfold due meet base;omega] at a
  refine ⟨by rw [←run_add];exact a.1,?_⟩
  intro i h
  rw [←run_add];exact a.2 _ (by omega)

theorem interfere (x : Nat) :
    let z := observed x x x
    ¬detector.eventually z ∧ Queue.Flare.first (Growth.replace z 6 false) 23 :=
  ⟨quiet (caught x),by simpa using restoreY (Nat.le_refl x)⟩

theorem suppress (l : x<y) :
    let z := observed x y x
    Queue.Flare.first z 34 ∧ ¬detector.eventually (Growth.replace z 13 true) := by
  have h := untouched (Nat.le_refl x) l
  rw [decide_eq_true rfl] at h
  exact ⟨leftOnly h,quiet (both (Nat.le_of_lt l))⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel
