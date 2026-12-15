import Rule30.CompassGrowthCounterRaceReaderShift

/-!
The comparison starts after 289 ticks. Successful intermediate
visits take 286. The equality case starts the first division pass
157 ticks after the last comparison sample.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Reader
open Stop (detector)

variable {p i x y : Nat}

theorem compare (y : Nat) (a : i≤p) (b : i≤x) :
    Took (test p i (x-i) y).pc (run (board p x (plan y)) (meet i))
      (Two.step (program p) (test p i (x-i) y)) := by
  have g := compareRead (plan y) a b
  have v : (idx p i).val=i := Nat.min_eq_left a
  rw [chooseX a b,branchX,g.1,g.2.1]
  unfold Took
  simp only [test,dispatch,route,sense,g.1,g.2.1,v]
  by_cases e : i=x
  · subst i
    rw [decide_eq_true rfl,if_pos rfl,if_pos rfl]
    by_cases h : x=p
    · subst x
      rw [decide_eq_true rfl,if_pos rfl,if_pos rfl]
      have f := Division.start p y
      have t : tickAt p (meet p) (2+0)=157 := by unfold tickAt visit meet;omega
      refine ⟨157,rfl,?_,?_⟩
      · rw [←t]
        exact At.down f 0 (Nat.zero_le _)
      intro j l
      exact atFirst f (i:=2+0) (by omega) (by omega) (by omega)
    rw [decide_eq_false h,if_neg (show ¬false=true by decide),if_neg (show ¬false=true by decide)]
    refine ⟨1,rfl,?_,?_⟩
    · rw [←run_add]
      exact .stop _ _ (remaining (low _ (by omega)) (by omega) (by omega))
    intro j l
    rw [←run_add]
    exact Cascade.safe _ a b (by omega)
  rw [decide_eq_false e,if_neg (show ¬false=true by decide),if_neg (show ¬false=true by decide)]
  by_cases h : i=p
  · subst i
    rw [decide_eq_true rfl,if_pos rfl,if_pos rfl]
    refine ⟨1,rfl,?_,?_⟩
    · rw [←run_add]
      exact .stop _ _ (remaining (high _ (by omega)) (by omega) (by omega))
    intro j l
    rw [←run_add]
    exact Cascade.safe _ a b (by omega)
  rw [decide_eq_false h,if_neg (show ¬false=true by decide),if_neg (show ¬false=true by decide),Nat.sub_sub]
  refine ⟨286,rfl,?_,?_⟩
  · rw [←run_add,show meet i+286=meet (i+1) by unfold meet base;omega]
    exact .check x y (i+1) (by omega) (by omega)
  intro j l
  rw [←run_add]
  exact Cascade.safe _ (i:=i+1) (by omega) (by omega) (by unfold meet base;omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Reader
