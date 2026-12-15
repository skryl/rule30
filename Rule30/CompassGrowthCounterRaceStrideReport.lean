import Rule30.CompassGrowthCounterRaceStrideAlarm

/-!
One-cell temporal report at the exact source HALT visit.
This observer starts at tick zero on all inputs and need not
be told the first branch, meeting dates or intervention time.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride

variable {r : Nat → Row} {a i t k x y : Nat}

theorem Cold.still (h : Cold r a) (l : a+20≤i)
    (g : ∀ u,a+20≤u → u<i → ¬disagrees r 7 u) : mode r i=.listen := by
  induction l with
  | refl => exact h.armed
  | @step j m ih =>
    rw [mode,ih (fun u v b => g u v (by omega)),stable_bit (g j m (by omega))]
    rfl

theorem Cold.none (h : Cold r a) (s : Silence r (a+20)) (t : Nat) : ¬reports r t := by
  rintro ⟨i,_,p⟩
  by_cases l : i<a+20
  · exact h.early l p
  have b := h.still (by omega : a+20≤i) (fun _ v _ => s.seven _ v)
  rw [pulse,b,output,mismatch] at p
  exact s.seven _ (by omega) p

theorem Cold.activated (h : Cold r a) (s : Break r (a+20) k) (l : a+31≤k) :
    pulse r i ↔ i=k+2-11 := by
  have g := h.still (by omega : a+20≤k+2-11) (fun _ v b => s.beforeSeven _ v (by omega))
  rcases Nat.lt_trichotomy i (k+2-11) with e|e|e
  · refine iff_of_false ?_ (by omega)
    by_cases u : i<a+20
    · exact h.early u
    rw [pulse,h.still (by omega) (fun _ v b => s.beforeSeven _ v (by omega)),output,mismatch]
    exact s.beforeSeven _ (by omega) (by omega)
  · subst i
    rw [pulse,g,output,mismatch]
    exact iff_of_true s.seven rfl
  have v : mode r (k+2-11+1)=.spent := by
    rw [mode,g,mismatch.mpr s.seven]
    rfl
  exact iff_of_false (past v (by omega)) (by omega)

theorem Cold.report (h : Cold r a) (s : Break r (a+20) k) (l : a+31≤k) :
    reports r t ↔ t=k+2 := by
  constructor
  · rintro ⟨i,rfl,p⟩
    rw [h.activated s l] at p
    omega
  exact fun e => ⟨k+2-11,by omega,(h.activated s l).mpr rfl⟩

private theorem gate (x : Nat) : listen x=858*x+40+20 := by
  unfold listen change
  omega

theorem ordinary (x y t : Nat) :
    reports (run (Race.code.row (March.input x y))) t ↔ y≤x ∧ t=858*y+26 := by
  rw [March.encoded]
  by_cases h : y≤x
  · rw [(hot h).report]
    omega
  have g := quiet (by omega : x<y)
  rw [gate] at g
  exact iff_of_false ((cold (by omega : x<y)).none g t) (by omega)

theorem correct (x y : Nat) :
    Halts March.single March.done (March.start x y) ↔
    ∃t,reports (run (Race.code.row (March.input x y))) t := by
  rw [March.outcome]
  constructor
  · exact fun h => ⟨_,(ordinary ..).mpr ⟨h,rfl⟩⟩
  rintro ⟨t,g⟩
  exact ((ordinary ..).mp g).1

theorem altered (h : x<y) (j t : Nat) :
    let z := Race.code.row (March.input x y)
    let k := (endpoint x (March.size (y-x) j)).t
    reports (edit z k) t ↔ t=k+2 := by
  dsimp only
  have b := (clock h j).2
  rw [March.encoded,gate] at b
  rw [March.encoded]
  have u := amount h j
  exact (preserved h (by dsimp [endpoint,March.testX];omega)).report b
    (by dsimp [endpoint,March.testX];omega)

theorem live (h : x<y) (j : Nat) :
    let z := Race.code.row (March.input x y)
    let q := March.size (y-x) j
    let k := March.testX x+2+1144*q
    Fork x q k z ∧ (∀t,¬reports (run z) t) ∧ (∀t,reports (edit z k) t ↔ t=k+2) := by
  exact ⟨redirect h j,fun t v => Nat.not_le_of_gt h ((ordinary ..).mp v).1,altered h j⟩

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Stride
