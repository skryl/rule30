import Rule30.CompassGrowthCounterRaceReaderRefill

/-!
The switch to refill takes 11·(26−r) ticks, where r is the
current label's residue. The amount and its quotient cancel.
Consequently the finite control needs no absolute schedule.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Reader
open Stop (detector)

variable {p s m y i : Nat} {z : Row}

theorem drain_control (p y i : Nat) (z : Row) :
    dispatch p (drain p y i).pc z=
      if zero z then
        (if i=0 then (.bonus,12) else if Feedback.stop z then (.stop,12)
          else (.reload,11*(26-i%13)))
      else if (i+1)%13=0 then (.upX,1) else (.down (phase (i+1)),11) := by
  by_cases h : i=0
  · subst i
    simp [drain,dispatch,route,sense]
  have u : ((phase i).val+1)%13=(i+1)%13 := by dsimp [phase];omega
  simp only [drain,dispatch,if_neg h,route,sense,u,←next]
  rfl

theorem restart_delay (a : Drain p s m y z) :
    tickAt p s (m+y)+11*(26-y%13)=
      gap p s (m+y)+tickAt p (finish p (m+y)) (refill m y) := by
  have f := a.roomFor a.bound
  have v := (next_ok a.room y).2
  unfold tickAt gap finish refill visit at *
  omega

theorem down (a : Drain p s m y z) (b : i≤y) :
    Took (drain p y i).pc (run z (tickAt p s (m+i))) (Two.step (program p) (drain p y i)) := by
  have f := drain_read a b
  rw [chooseDrain a b,fromDrain,f.1,Took,drain_control,f.1]
  by_cases h : i=y
  · subst i
    simp only [decide_eq_true rfl,if_pos rfl]
    by_cases q : y=0
    · subst y
      rw [if_pos rfl,if_pos rfl]
      refine ⟨12,rfl,?_⟩
      apply inside a (by have := room a a.bound (Nat.le_refl _);omega)
      have g := a.roomFor a.bound
      rw [show tickAt p s (m+0)+12=gap p s (m+0)+1 by unfold tickAt gap finish;omega,run_add]
      apply At.more
      rintro ⟨k,v⟩
      rw [←run_add,Stop.fires] at v
      exact (heldAfter (empty a) (by decide) _).1.quiet (by decide) (by unfold color;omega) v
    rw [if_neg q,if_neg q,f.2 rfl]
    cases e : hit (phase y)
    · simp only [Bool.false_eq_true,if_false]
      have w := transfer a (by omega) e
      refine ⟨11*(26-y%13),rfl,?_⟩
      apply across a w (restart_delay a)
      exact .reload w a.room.1 0 (Nat.zero_le _)
    simp only [if_true]
    exact ⟨12,rfl,toStop a ((flag a.room.1 _).trans e) _ _⟩
  simp only [decide_eq_false h,Bool.false_eq_true,if_false]
  have u := room a (i:=m+i) (by omega) (by omega)
  by_cases q : (i+1)%13=0
  · rw [if_pos q,if_pos q]
    exact ⟨1,rfl,inside a (by omega) (.upX a i (by omega) q)⟩
  rw [if_neg q,if_neg q]
  refine ⟨11,by simp [drain],inside a (by omega) ?_⟩
  rw [←schedule a (i:=m+i) (by omega) 1,Nat.add_assoc]
  exact .down a (i+1) (by omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Reader
