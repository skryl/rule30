import Rule30.WatchHeadCanalLaneGrowthRun

/-! Command labels stop at the first mark. Negative runs use the
same raw Queue times even after the detector has locked. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Growth

def related (n : Nat) (s : CTS.Config program) (x : Row) :=
  ∃ a b k, s=current a b k ∧ x=run (place n a b) (time a b k) ∧
    ∀ i<k, ¬goal.marked (current a b i)

theorem markTime : time true false 3=63810 := by decide +kernel

private theorem before {k : Nat} (q : ∀ i<k, ¬goal.marked (current true false i)) :
    k≤3 := by
  apply Decidable.byContradiction
  intro p
  exact q 3 (by omega) generation.2.2.2.2.1

variable (n : Nat)

private theorem finish {s : CTS.Config program} {x : Row} (h : related n s x)
    (g : goal.marked s) : Watched.alarm.eventually x := by
  obtain ⟨a,b,k,rfl,rfl,p⟩ := h
  obtain ⟨rfl,rfl⟩ := (event a b).mp ⟨k,g⟩
  have u : k=3 := by
    have e := before p
    apply Decidable.byContradiction
    intro q
    exact generation.2.2.2.1 _ (by omega) g
  rw [u,markTime]
  refine ⟨8233191+129*n,?_⟩
  rw [←run_add,show 63810+(8233191+129*n)=8297001+129*n by omega]
  exact (first n).1

private theorem progress {s : CTS.Config program} {x : Row} (h : related n s x)
    (g : ¬goal.marked s) :
    ∃ d : Nat, 0<d ∧ related n (CTS.next s) (run x d) ∧
      (∀ u<d, ¬Watched.alarm.fires (run x u)) := by
  obtain ⟨a,b,k,rfl,rfl,p⟩ := h
  have v (i : Nat) (l : i<k+1) : ¬goal.marked (current a b i) := by
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with j|j
    · exact p i j
    exact j.symm ▸ g
  refine ⟨18*duration a b k,by have := positiveDuration a b k;omega,?_,?_⟩
  · exact ⟨a,b,k+1,(advance a b k).symm,by rw [←run_add,nextTime],v⟩
  intro u l t
  rw [←run_add] at t
  by_cases w : a=true ∧ b=false
  · obtain ⟨rfl,rfl⟩ := w
    have e := before v
    have q : time true false (k+1)≤63810 := by
      rw [←markTime]
      rcases Nat.lt_or_eq_of_le e with r|r
      · exact Nat.le_of_lt (increasing _ _ r)
      rw [r];exact Nat.le_refl _
    rw [nextTime] at q
    exact (first n).2 _ (by omega) t
  exact dark n a b w ⟨_,t⟩

def simulation : Simulation (@CTS.next program) goal.marked Watched.alarm where
  Rel := related n
  finish := finish n
  advance := progress n

theorem initial (a b : Bool) : (simulation n).Rel (source a b) ((code n).row [a,b]) :=
  ⟨a,b,0,rfl,installed n a b,by intro i h;omega⟩

theorem result (a b : Bool) :
    marked a b ↔ Watched.alarm.eventually ((code n).row [a,b]) :=
  (simulation n).correct (initial n a b)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Lane.Growth
