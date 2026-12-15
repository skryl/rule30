import Rule30.WatchHeadCanalProbe

/-! Read the upper field once in each thirteen-tick cycle. This is
a description of the physical arm, with no schedule or state fed
back into the evolution. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Probe

def testAt (x : Row) (b : Int) (j : Nat) := request (run x (13*j)) b

variable {x : Row} {b : Int} {k : Nat}

theorem waiting (h : Armed x b) (q : ∀ i<13*k, ¬hit (run x i) b) :
    Armed (run x (13*k)) b ∧ ∀ i<k, testAt x b i=false := by
  induction k with
  | zero => exact ⟨h,fun i l => by omega⟩
  | succ k ih =>
    obtain ⟨a,e⟩ := ih (fun i l => q _ (by omega))
    have z : request (run x (13*k)) b=false := Bool.eq_false_iff.mpr (by
      intro m
      have p := (high a m).1
      rw [←run_add] at p
      exact q _ (by omega) p)
    rw [Nat.mul_succ]
    rw [run_add]
    refine ⟨(low a z).2,?_⟩
    intro i l
    by_cases f : i=k
    · subst i;exact z
    exact e _ (by omega)

theorem ready (h : Armed x b) (q : ∀ i<k, testAt x b i=false) :
    Armed (run x (13*k)) b ∧ ∀ i<13*k, ¬hit (run x i) b := by
  induction k with
  | zero => exact ⟨h,fun i l => by omega⟩
  | succ k ih =>
    obtain ⟨a,e⟩ := ih (fun i l => q _ (by omega))
    obtain ⟨f,l⟩ := low a (q k (by omega))
    rw [Nat.mul_succ,run_add]
    refine ⟨l,?_⟩
    intro i hi
    by_cases g : i<13*k
    · exact e i g
    rw [show i=13*k+(i-13*k) by omega,run_add]
    exact (f.1 _ (by omega)).2

theorem signal (h : Armed x b) :
    First x b (13*k+7) ↔ (∀ i<k, testAt x b i=false) ∧ testAt x b k=true := by
  constructor
  · intro g
    obtain ⟨a,e⟩ := waiting (k:=k) h (fun i l => g.2 i (by omega))
    refine ⟨e,?_⟩
    cases z : testAt x b k with
    | true => rfl
    | false =>
      have f := ((low a z).1.1 7 (by decide)).2
      rw [←run_add] at f
      exact False.elim (f g.1)
  rintro ⟨p,q⟩
  obtain ⟨a,e⟩ := ready h p
  obtain ⟨u,v⟩ := high a q
  refine ⟨by rwa [run_add],?_⟩
  intro i hi
  by_cases g : i<13*k
  · exact e i g
  rw [show i=13*k+(i-13*k) by omega,run_add]
  exact v _ (by omega)

theorem quiet (h : Armed x b) :
    (∀ i, ¬hit (run x i) b) ↔ ∀ j, testAt x b j=false := by
  constructor
  · exact fun f j => (waiting (k:=j+1) h (fun i _ => f i)).2 j (by omega)
  exact fun f i => (ready (k:=i+1) h (fun j _ => f j)).2 i (by omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Probe
