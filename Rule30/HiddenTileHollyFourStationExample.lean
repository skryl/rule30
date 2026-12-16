import Rule30.HiddenTileHollyFourStationEdit

/-! A common fixed pair of periodic exteriors supports both the live
and stopped runs. A separate control family copies the head at an
arbitrarily late selected turn. Its exteriors may depend on that turn. -/
namespace Rule30.HiddenTile.Holly.Home.Four.Station

theorem commonEncoding :
    ∃e : Encoding,∀i,Ready (e.row (Queue.tape i)) repeatN 0 i := by
  obtain ⟨e,h⟩ := periodic (p:=repeatN) (n:=0) (s:=1) ⟨by decide,fun _ _ => rfl⟩
  exact ⟨e,fun i => by simpa only [Queue.tape.round] using h (Queue.tape i)⟩

theorem Ready.paired {x y : Row} (g : Ready x repeatN 0 0) (h : Ready y repeatN 0 5)
    (t : Nat) : run x t sensor≠run y t sensor ↔ ∃r,t=mark (2+r) := by
  have e := g.compare h t
  rw [decide_eq_true (never _ _)] at e
  rw [e]
  simp [delayed]
  unfold period mark
  constructor
  · intro q;exact ⟨t/69537-2,by unfold period;omega⟩
  rintro ⟨r,q⟩
  unfold period at q;omega

theorem Ready.exact {x y : Row} (g : Ready x repeatN 0 0) (h : Ready y repeatN 0 5)
    (t : Nat) : changed x 0 t sensor=run y t sensor := by
  have e := (g.difference 0 t).trans (g.paired h t).symm
  generalize changed x 0 t sensor=a at *
  generalize run x t sensor=b at *
  generalize run y t sensor=c at *
  cases a <;> cases b <;> cases c <;> simp_all

theorem beforeTest (m k : Nat) (l : k≤3*m) :
    state (maps (testAt m)) 0 0 k=state (maps repeatN) 0 0 k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [state,state,ih (by omega),maps,maps]
    simp [testAt,repeatN,show k≠3*m by omega]

theorem testStep (m : Nat) : state (maps (testAt m)) 0 0 (3*m+1)=2 := by
  rw [state,beforeTest m _ (by omega),(cycle _ _).1,maps,Nat.zero_add,
      testAt,decide_eq_true (rfl : 3*m=3*m)]
  rfl

theorem testStop (m r : Nat) : state (maps (testAt m)) 0 0 (3*m+2+r)=4 := by
  induction r with
  | zero =>
    rw [Nat.add_zero,state,testStep,maps]
    cases testAt m (0+(3*m+1)) <;> rfl
  | succ r ih =>
    rw [←Nat.add_assoc,state,ih,maps]
    cases testAt m (0+(3*m+2+r)) <;> rfl

theorem testThreshold (m k : Nat) : state (maps (testAt m)) 0 0 k=4 ↔ 3*m+2≤k := by
  by_cases h : 3*m+2≤k
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨fun _ => h,fun _ => testStop _ _⟩
  rw [iff_false_intro h,iff_false]
  by_cases u : k=3*m+1
  · rw [u,testStep];decide
  rw [beforeTest m _ (by omega)]
  exact never _ _

theorem programmed (m : Nat) :
    ∃e : Encoding,∀t,
      (found (e.row (Queue.tape 0)) t ↔ ∃k,t=anchor k ∧ 3*m+2≤k) ∧
      (detector.fires (run (e.row (Queue.tape 0)) t) ↔ ∃k,t=anchor k ∧ 3*m+2≤k) := by
  have a : Repeats (testAt m) (3*m+1) 1 := by
    refine ⟨by decide,fun k l => ?_⟩
    simp [testAt,show k≠3*m by omega,show k+1≠3*m by omega]
  obtain ⟨e,h⟩ := periodic a
  have r := h (Queue.tape 0)
  rw [Queue.tape.round] at r
  refine ⟨e,fun t => ?_⟩
  simp only [r.vertical,r.spatial,testThreshold,true_and]

end Rule30.HiddenTile.Holly.Home.Four.Station
