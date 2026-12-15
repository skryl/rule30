import Rule30.CompassGrowthCounterRaceChaseCompare

/-!
The Y scanner uses pins 4 and 5. Its first real INC X arm
uses the following site-six write. On a cold terminal it waits
the finite delay selected by the current label.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Chase
open Stop (detector)
variable {p s m y i : Nat} {r : Option (Fin 13)} {z : Row}

theorem downOrder (a : Pass p s m y r z) (b : i≤y) :
    issue (drain p y i).pc 0 (drainAt i) (run z (visit p (m+i)))=
      if i=y then (if i=0 then go .bonus 12 else
        if hit (phase i) then go .stop 12 else go (.boot (phase i)) (11*(26-i%13)))
      else if (i+1)%13=0 then go .upX 1 else go (.down (phase (i+1))) 11 := by
  have f := pins a b
  by_cases h : i=0
  · subst i
    rw [drain,if_pos rfl,issue,route,taps]
    simp only [f.1,decide_eq_true_eq]
    rfl
  simp only [drain,if_neg h,issue,route,taps]
  rw [f.1,show ((phase i).val+1)%13=(i+1)%13 by dsimp [phase];omega,←Feedback.next]
  by_cases e : i=y
  · simp only [decide_eq_true e,if_true,if_pos e,f.2 e]
    rfl
  simp [e]

theorem down (a : Pass p s m y r z) (b : i≤y) :
    Advances (drain p y i) (drainAt i) 0 (run z (visit p (m+i))) := by
  have g := a.stage.roomFor (i:=m+i) (by omega)
  rw [Advances,downOrder a b,down_step _ _ _ b]
  by_cases h : i=y
  · subst i
    simp only [if_true]
    by_cases e : y=0
    · subst y
      simp only [if_true]
      apply inside a (v:=finish p (m+0)+1) rfl rfl (by omega) (by omega)
      rw [run_add];exact .more (a.final rfl (by decide +kernel))
    simp only [if_neg e]
    cases f : hit (phase y)
    · simp only [Bool.false_eq_true,if_false]
      apply after a f (v:=date p m y 0) rfl (by dsimp [go,date,visit,refill];omega) (by omega)
        (by unfold date origin lastX delay visit;split <;> omega)
      rw [arriveTeam,go,applyAction,ready]
      exact .reload a (by omega) f 0 (by omega)
    simp only [if_true]
    apply inside a (v:=finish p (m+y)+1) rfl rfl (by omega) (by omega)
    refine .stop _ _ ⟨8,.inl rfl,?_⟩
    have k := a.stage.ready.hot (by omega) ((flag a.stage.room.1 y).trans f)
    have k' := firstAfter k (u:=finish p (m+y)+1-s) (v:=8) (by unfold finish;omega)
    rw [←run_add,Nat.add_sub_of_le (by unfold finish;omega)] at k'
    exact k'
  simp only [if_neg h]
  by_cases e : (i+1)%13=0
  · simp only [if_pos e]
    apply inside a (v:=visit p (m+i)+1) rfl rfl (by omega) (by unfold finish visit;omega)
    rw [arriveTeam,go,applyAction,writing]
    exact .upX a i (by omega) e
  simp only [if_neg e]
  have d : (drain p y (i+1)).pc=.down (phase (i+1)) := by simp [drain]
  apply inside a (v:=visit p (m+(i+1))) d.symm (by dsimp [visit,go];omega)
    (by omega) (by unfold finish visit;omega)
  rw [arriveTeam,go,applyAction,ordinary e]
  exact .down a (i+1) (by omega)

theorem carry (a : Pass p s m y r z) (b : i<y) (e : (i+1)%13=0) :
    Advances (extra p y i) (writeAt i) 0 (run z (visit p (m+i)+1)) := by
  have h := a.stage.roomFor (i:=m+i) (by omega)
  have g := a.stage.zero (i:=m+i) (by omega) (by omega)
  rw [decide_eq_true (by omega)] at g
  rw [Advances,extra_step _ _ _ e]
  dsimp only [extra,issue,route,taps]
  rw [g,if_pos rfl]
  have d : (drain p y (i+1)).pc=.down (phase 0) := by
    simp [drain,show phase (i+1)=phase 0 from Fin.ext e]
  apply inside a (v:=visit p (m+(i+1))) d.symm (by dsimp [visit];omega)
    (by omega) (by unfold finish visit;omega)
  rw [arriveTeam,applyAction,credit e]
  exact .down a (i+1) (by omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Chase
