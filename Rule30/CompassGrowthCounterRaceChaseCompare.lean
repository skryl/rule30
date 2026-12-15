import Rule30.CompassGrowthCounterRaceChaseObservation

/-!
The initial comparison uses raw sites 6 and 13. During
every comparison interval both walkers remain at the station.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Chase
open Stop (detector)
variable {p x i : Nat}

theorem compare (y : Nat) (a : i≤p) (b : i≤x) :
    Advances (test p i (x-i) y) dock 0
      (run (board p x (plan y)) (Cancel.meet i)) := by
  let z := run (board p x (plan y)) (Cancel.meet i)
  have f := compareRead (plan y) a b
  have g : z 6=decide (i=p) := by
    have h := f.2.2 (z 6)
    have k : Growth.replace z 6 (z 6)=z := by
      funext j
      by_cases l : j=6
      · subst j;rfl
      rw [Growth.replace,if_neg l]
    change step (Growth.replace z 6 (z 6)) 7=z 6 at h
    rw [k] at h
    exact h.symm.trans f.2.1
  unfold z at g
  have v : (idx p i).val=i := Nat.min_eq_left a
  rw [Advances,Sum.fromX a b,branchX,f.1,f.2.1]
  dsimp only [issue,test,route,taps]
  rw [f.1,g,v]
  simp only [decide_eq_true_eq]
  by_cases h : i=x
  · subst x
    simp only [if_true]
    by_cases u : i=p
    · subst p
      simp only [if_true]
      apply between (v:=visit i 2) rfl (by dsimp [go,visit,Cancel.meet])
      · rw [arriveTeam,go,applyAction,quiet];exact .down (start i y) 0 (by omega)
      intro t l q
      exact (start i y).safe l (by unfold visit at q;unfold finish visit;omega)
    simp only [if_neg u]
    apply between (v:=Cancel.meet i+1) rfl rfl
    · exact .stop _ _ ⟨22,.inr (.inl rfl),firstAfter (Cascade.low _ (by omega)) rfl⟩
    exact fun _ _ _ => Cascade.safe _ a b (by omega)
  simp only [if_neg h]
  by_cases u : i=p
  · subst i
    simp only [if_true]
    apply between (v:=Cancel.meet p+1) rfl rfl
    · exact .stop _ _ ⟨33,.inr (.inr rfl),firstAfter (Cascade.high _ (by omega)) rfl⟩
    exact fun _ _ _ => Cascade.safe _ a b (by omega)
  simp only [if_neg u,Nat.sub_sub]
  apply between (v:=Cancel.meet (i+1)) rfl (by dsimp [Cancel.meet,base,go];omega)
  · rw [arriveTeam,go,applyAction,quiet]
    exact .check x y (i+1) (by omega) (by omega)
  exact fun _ _ _ => Cascade.safe _ (show i+1≤p by omega) (show i+1≤x by omega) (by omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Chase
