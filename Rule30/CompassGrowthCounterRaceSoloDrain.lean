import Rule30.CompassGrowthCounterRaceSoloLink

/-!
The passive scanner and both types of walkers issue
identical labels through comparison, drain and INC X.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo
variable {p s m x y i : Nat} {r : Option (Fin 13)} {z : Row}

theorem compare (y : Nat) (a : i≤p) (b : i≤x) :
    Advances (.check (idx p i)) 0 dock Chase.dock
      (run (board p x (plan y)) (Cancel.meet i)) := by
  let w := run (board p x (plan y)) (Cancel.meet i)
  have f := compareRead (plan y) a b
  have g : w 6=decide (i=p) := by
    have h := f.2.2 (w 6)
    have k : Growth.replace w 6 (w 6)=w := by
      funext j
      by_cases l : j=6
      · subst j;rfl
      rw [Growth.replace,if_neg l]
    change step (Growth.replace w 6 (w 6)) 7=w 6 at h
    rw [k] at h
    exact h.symm.trans f.2.1
  unfold w at g
  have v : (idx p i).val=i := Nat.min_eq_left a
  dsimp only [Advances,Chase.issue,Chase.route,Chase.taps]
  rw [f.1,g,v]
  simp only [decide_eq_true_eq]
  by_cases h : i=x
  · subst x
    simp only [if_true]
    by_cases u : i=p
    · subst p
      simp only [if_true]
      apply between (v:=visit i 2) (by dsimp [Chase.go,visit,Cancel.meet])
      rw [arrive,Chase.arriveTeam,Chase.go,command,idle,Chase.applyAction,Chase.quiet]
      exact .down (start i y) 0 (by omega)
    rw [if_neg u];exact .stop _ _ _
  rw [if_neg h]
  by_cases u : i=p
  · rw [if_pos u];exact .stop _ _ _
  rw [if_neg u]
  apply between (v:=Cancel.meet (i+1)) (by dsimp [Cancel.meet,base,Chase.go];omega)
  rw [arrive,Chase.arriveTeam,Chase.go,command,idle,Chase.applyAction,Chase.quiet]
  exact .check x y (i+1) (by omega) (by omega)

theorem down (a : Pass p s m y r z) (b : i≤y) :
    Advances (drain p y i).pc 0 (drainAt y i) (Chase.drainAt i)
      (run z (visit p (m+i))) := by
  rw [Advances,Chase.downOrder a b]
  by_cases h : i=y
  · subst i
    simp only [if_true]
    by_cases e : y=0
    · rw [if_pos e];exact .more _ _ _
    rw [if_neg e]
    cases f : hit (phase y)
    · simp only [Bool.false_eq_true,if_false]
      apply between (v:=date p m y 0) (by dsimp [Chase.go,date,visit,refill];omega)
      rw [arrive,Chase.arriveTeam,Chase.go,command,ready a,Chase.applyAction,Chase.ready]
      exact .reload a (by omega) f 0 (by omega)
    rw [if_pos rfl];exact .stop _ _ _
  rw [if_neg h]
  by_cases e : (i+1)%13=0
  · rw [if_pos e]
    apply between (v:=visit p (m+i)+1) rfl
    rw [arrive,Chase.arriveTeam,Chase.go,command,writing a (by omega),Chase.applyAction,Chase.writing]
    exact .upX a i (by omega) e
  rw [if_neg e]
  apply between (v:=visit p (m+(i+1))) (by dsimp [visit,Chase.go];omega)
  rw [arrive,Chase.arriveTeam,Chase.go,command,ordinary a (by omega) e,Chase.applyAction,Chase.ordinary e]
  exact .down a (i+1) (by omega)

theorem carry (a : Pass p s m y r z) (b : i<y) (e : (i+1)%13=0) :
    Advances (p:=p) .upX 0 (writeAt y i) (Chase.writeAt i)
      (run z (visit p (m+i)+1)) := by
  have h := a.stage.roomFor (i:=m+i) (by omega)
  have g := a.stage.zero (i:=m+i) (by omega) (by omega)
  rw [decide_eq_true (by omega)] at g
  simp only [Advances,Chase.issue,Chase.route,Chase.taps,g,if_true]
  apply between (v:=visit p (m+(i+1))) (by dsimp [visit];omega)
  rw [arrive,Chase.arriveTeam,command,credit a b e,Chase.applyAction,Chase.credit e]
  have d : (drain p y (i+1)).pc=.down (phase 0) := by
    simp [drain,show phase (i+1)=phase 0 from Fin.ext e]
  rw [←d]
  exact .down a (i+1) (by omega)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Cancel.Feedback.Cascade.Division.Store.Sum.Solo
