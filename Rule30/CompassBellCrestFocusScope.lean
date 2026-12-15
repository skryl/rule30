import Rule30.CompassBellCrestFocusRequest

/-!
The clock and its immediate inputs are rigid on every silent run.
The statements apply to every original period-533 comparator.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Blind

variable {x y : Row} {b : Int} {j t : Nat}

theorem start (p : ∀ i≤5, x i=base i) : Start x 0 := by
  refine ⟨?_,(28,99),by decide,?_⟩
  · intro i
    rw [p _ (by omega)]
    exact intact 0 i
  rw [read,p _ (by decide),p _ (by decide),p _ (by decide),p _ (by decide),p _ (by decide)]
  decide +kernel

theorem comparison (o : Op) (m n : Nat) : Start (board o m n) 0 := by
  apply start
  intro i e
  have a : 25≤(ports o).1 := by cases o <;> decide
  have b := (offsets o).2.1
  rw [literal,if_neg]
  unfold firstPort secondPort origin
  omega

theorem Start.same (h : Start x b) (g : Start y b)
    (l : Quiet x b (t+6)) (r : Quiet y b (t+6)) :
    ∀ i≤b+2,run x t i=run y t i := by
  intro i m
  rcases (show i≤b ∨ i=b+1 ∨ i=b+2 by omega) with e|e|e
  · obtain ⟨_,u⟩ := stateAt h (l.shorten (show t≤t+6 by omega))
    obtain ⟨_,v⟩ := stateAt g (r.shorten (show t≤t+6 by omega))
    rw [show i=b-↑(b-i).toNat by omega,u.1,v.1]
  · rw [e,h.one (l.shorten (by omega)),g.one (r.shorten (by omega))]
  rw [e,h.two l,g.two r]

theorem Start.unseen (h : Start x 0) (g : Start y 0)
    (l : ¬Watched.alarm.eventually x) (r : ¬Watched.alarm.eventually y) :
    ∀ t,∀ i≤2,run x t i=run y t i := by
  intro t
  exact h.same g (fun i _ a => l ⟨i,(Canal.atZero _).mpr a⟩)
    (fun i _ a => r ⟨i,(Canal.atZero _).mpr a⟩)

theorem Start.rings (h : Start x 0) :
    Watched.alarm.eventually x ↔ ∃ j,flags x 0 j=true := by
  constructor
  · rintro ⟨t,g⟩
    apply Classical.byContradiction
    intro q
    exact h.silent.mpr (fun i => Bool.eq_false_iff.mpr (fun e => q ⟨_,e⟩))
      t ((Canal.atZero _).mp g)
  rintro ⟨j,u⟩
  apply Classical.byContradiction
  intro g
  have e := h.silent.mp (fun i p => g ⟨i,(Canal.atZero _).mpr p⟩) j
  rw [u] at e
  contradiction

theorem comparator (o : Op) (m n : Nat) :
    (∃ j,flags (board o m n) 0 j=true) ↔ result o m n=true := by
  rw [←(comparison _ _ _).rings,reports]

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Blind
