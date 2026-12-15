import Rule30.CompassGrowthCounterSwitchDrain

/-!
One full stable cycle suffices. If its ending wire is high, the
same tests and transitions keep it high forever. If low, the next
X guard either halts or confirms an earlier halt.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Switch

variable {k : Nat} (p : Program k) (m : Money) (b : Bool)

theorem end_eq : limit k m=endCycle k m+(k+1) := by
  rw [limit,Nat.succ_mul,endCycle]

theorem same {t : Nat} (g : limit k m≤t) :
    transition p m t=transition p m (t-(k+1)) := by
  obtain ⟨a,d⟩ := repeats (operations p) m t g
  rw [transition,transition,test,test,a,d]

theorem sustained (g : control p m b (limit k m)=true) {t : Nat}
    (l : endCycle k m≤t) : control p m b t=true := by
  have f := end_eq (k:=k) m
  induction t using Nat.strongRecOn with
  | ind t ih =>
    by_cases e : t≤limit k m
    · cases h : control p m b t
      · have a := holds p m b l e h
        rw [g] at a
        contradiction
      rfl
    cases t with
    | zero => omega
    | succ t =>
      have w := ih t (by omega) (by omega)
      have u := ih (t-(k+1)+1) (by omega) (by omega)
      rw [control,ih _ (by omega) (by omega)] at u
      rw [control,w,same p m (by omega)]
      exact u

def count (k : Nat) (m : Money) := limit k m+1

theorem stable : control p m b (count k m)=control p m b (limit k m) := by
  have a := end_eq (k:=k) m
  unfold count
  cases g : control p m b (limit k m)
  · exact holds p m b (by omega) (by omega) g
  exact sustained p m b g (by omega)

theorem complete :
    Halts (Two.step (machine p)) (Two.stopped (machine p)) (start m b k) ↔
      control p m b (count k m)=false := by
  have a := end_eq (k:=k) m
  rw [stable]
  constructor
  · rintro ⟨t,h⟩
    cases e : control p m b (limit k m)
    · rfl
    have d : ∀ i≥t,(state p m b i).pc=none := by
      intro i l
      induction i with
      | zero => rw [show 0=t by omega];exact (stopped p _).mp h
      | succ i ih =>
        by_cases j : i+1=t
        · rw [j];exact (stopped p _).mp h
        exact (failure p m b _).mpr (.inl (ih (by omega)))
    have z := (dark p m b (d (t+limit k m) (by omega))).2
    rw [sustained p m b e (by omega)] at z
    contradiction
  intro g
  refine ⟨count k m,(stopped p _).mpr ?_⟩
  apply (failure p m b (limit k m)).mpr
  exact .inr ((released p m _ _).mpr
    ⟨guard p (bound k m+1),spent p m (by omega),g⟩)

theorem endpoint :
    (state p m b (count k m)).pc=none ↔ control p m b (count k m)=false := by
  refine ⟨fun a => (dark p m b a).2,?_⟩
  intro g
  rw [stable] at g
  have a := end_eq (k:=k) m
  apply (failure p m b (limit k m)).mpr
  exact .inr ((released p m _ _).mpr
    ⟨guard p (bound k m+1),spent p m (by omega),g⟩)

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Switch
