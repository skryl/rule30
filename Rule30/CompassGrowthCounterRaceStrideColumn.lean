import Rule30.CompassGrowthCounterRaceStrideApproach

/-!
The first discrepancy between samples eleven ticks apart
separates the two directions of arrival. A second comparison
two ticks later distinguishes them without an external phase.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride

def firstBreak (r : Nat → Row) (i : Nat) :=
  disagrees r 7 i ∧ ∀u<i,¬disagrees r 7 u

def Hot (r : Nat → Row) (i : Nat) := firstBreak r i ∧ disagrees r 7 (i+2)
def Cold (r : Nat → Row) (i : Nat) := firstBreak r i ∧ ¬disagrees r 7 (i+2)

variable {r : Nat → Row} {x y t i j : Nat}

theorem firstBreak.unique (a : firstBreak r i) (b : firstBreak r j) : i=j := by
  rcases Nat.lt_trichotomy i j with l|l|l
  · exact False.elim (b.2 _ l a.1)
  · exact l
  exact False.elim (a.2 _ l b.1)

private theorem plain (a : t<858*x+51) (b : t<858*y+12) :
    run (March.physical x y) t 7=Queue.Flare.bit (19+39*↑t) := by
  rw [March.physical,above _ _ _ (by unfold right change;omega),
    before _ _ (by unfold head;omega),periodic]
  exact Queue.Flare.same (by omega)

theorem hot (h : y≤x) : Hot (run (March.physical x y)) (858*y+2) := by
  have p (d : Nat) (l : d≤15) :
      run (March.physical x y) (858*y+d) 7=run (upper (3*y)) (858*y+d) 7 := by
    rw [March.physical,above _ _ _ (by unfold right change;omega)]
  obtain ⟨a,b,c⟩ := readings y
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [disagrees,show 858*y+2+11=858*y+13 by omega,p _ (by decide),b,
      plain (by omega) (by omega),Queue.Flare.same (j:=19+39*2) (by omega)]
    decide
  · intro u e g
    apply g
    rw [plain (t:=u) (by omega) (by omega)]
    by_cases v : u+11=858*y+12
    · rw [v,p _ (by decide),a,Queue.Flare.same (j:=19+39) (by omega)]
      decide
    rw [plain (by omega) (by omega)]
    exact Queue.Flare.same (by omega)
  rw [disagrees,show 858*y+2+2+11=858*y+15 by omega,p _ (by decide),c,
    plain (by omega) (by omega),Queue.Flare.same (j:=19+39*4) (by omega)]
  decide

theorem cold (h : x<y) : Cold (run (March.physical x y)) (858*x+40) := by
  have a : 3*x<3*y := by omega
  have p (u d k : Nat) (l : d≤4) (b : u+d=55) (e : k+d=10) :
      run (March.physical x y) (858*x+u) 7=cell d k := by
    have g := Race.trace (3*x) (t:=858*x+u) (d:=d) (by omega)
      (by unfold change;omega) k (by omega)
    rw [March.physical,beneath a (by unfold change;omega) (by decide)]
    rwa [show (17:Int)-↑d-↑k=7 by omega] at g
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [disagrees,show 858*x+40+11=858*x+51 by omega,
      p _ 4 6 (by decide) (by decide) (by decide),
      plain (by omega) (by omega),Queue.Flare.same (j:=19+39*40) (by omega)]
    decide
  · intro u e g
    apply g
    rw [plain (by omega) (by omega),plain (by omega) (by omega)]
    exact Queue.Flare.same (by omega)
  intro g
  apply g
  rw [show 858*x+40+2+11=858*x+53 by omega,p _ 2 8 (by decide) (by decide) (by decide),
    plain (by omega) (by omega),Queue.Flare.same (j:=19+39*42) (by omega)]
  decide

theorem preserved (h : x<y) (l : 858*x+53<t) :
    Cold (edit (March.physical x y) t) (858*x+40) := by
  obtain ⟨⟨a,b⟩,c⟩ := cold h
  have g (u : Nat) (p : u≤858*x+42) : disagrees (edit (March.physical x y) t) 7 u ↔
      disagrees (run (March.physical x y)) 7 u := by
    rw [disagrees,edit,if_pos (by omega),edit,if_pos (by omega)]
    rfl
  exact ⟨⟨(g _ (by omega)).mpr a,fun u e f => b u e ((g _ (by omega)).mp f)⟩,
    fun e => c ((g _ (by omega)).mp e)⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride
