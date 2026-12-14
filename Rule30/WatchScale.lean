import Rule30.WatchCounter

/-!
The counter is one-sided. Adding k leading blocks preserves every
transition before a report and raises all those depths by k.
The test of the former zero becomes an ordinary decrement.
-/
namespace Rule30.Watched.Control.Edge

def lift (k : Nat) (p : Machine) : Machine := (k+p.1,p.2)

def reach : Nat → Machine → Option Machine
  | 0,p => some p
  | t+1,p => if stop p then none else reach t (advance p)

variable {p q : Machine} {t : Nat}

theorem lift_safe (h : ¬ stop p) (k : Nat) : ¬stop (lift k p) := by
  rintro ⟨a,b⟩
  exact h ⟨(Nat.add_eq_zero_iff.mp a).2,b⟩

theorem lift_step (h : ¬stop p) (k : Nat) :
    advance (lift k p)=lift k (advance p) := by
  cases e : p.2.testBit 0 with
  | true =>
    have n : 0<p.1 := Nat.pos_of_ne_zero fun h0 => h ⟨h0,e⟩
    simp [advance,lift,e]
    omega
  | false => simp [advance,lift,e,Nat.add_assoc]

theorem at_zero (h : stop p) (k : Nat) :
    advance (lift (k+1) p)=(k,pass (block p.2)) ∧ ¬stop (lift (k+1) p) := by
  simp [advance,lift,h.1,h.2,stop]

theorem scale (h : reach t p=some q) (k : Nat) :
    reach t (lift k p)=some (lift k q) := by
  induction t generalizing p with
  | zero => rw [reach,Option.some.inj (show some p=some q from h)]
  | succ t ih =>
    rw [reach] at h
    split at h
    · contradiction
    rename_i s
    rw [reach,if_neg (lift_safe s k),lift_step s]
    exact ih h

theorem travel (h : reach t p=some q) : Gap (seed p) (4*t) (seed q) := by
  induction t generalizing p with
  | zero =>
    rw [Option.some.inj (show some p=some q from h)]
    exact Gap.refl _
  | succ t ih =>
    rw [reach] at h
    split at h
    · contradiction
    rename_i s
    rw [Nat.mul_succ,Nat.add_comm]
    exact (step s).trans (ih h)

theorem growth {i : Nat} (h : reach t p=some q) (e : Top (raw p) i) :
    Top (raw q) (i+4*t) := by
  induction t generalizing p i with
  | zero =>
    rw [←Option.some.inj (show some p=some q from h)]
    exact e
  | succ t ih =>
    rw [reach] at h
    split at h
    · contradiction
    rename_i s
    rw [Nat.mul_succ,show i+(4*t+4)=i+4+4*t by omega]
    apply ih h
    rw [word_step s]
    exact (((e.tick false).tick true).tick true).tick true

theorem report (h : reach t p=some q) (s : stop q) :
    First (seed p) (4*t) := (travel h).report ((gate _).mpr s)

theorem extra (h : reach t p=some q) (s : stop q) (k : Nat) :
    Gap (seed (lift (k+1) p)) (4*t+4) (seed (k,pass (block q.2))) := by
  obtain ⟨e,g⟩ := at_zero s k
  rw [←e]
  exact (travel (scale h _)).trans (step g)

open Store.Banks in
theorem silent {m b : Bool} (h : Tagged p.2 m b) :
    ¬alarm.eventually (seed p) := by
  have a (x n : Nat) {q : Bool} (e : Tagged x m q) : ∀ j, ¬alarm.fires (run (seed (n,x)) j) := by
    intro j
    induction j using Nat.strongRecOn generalizing x n q with
    | ind j ih =>
      have s : ¬stop (n,x) := fun u => Bool.false_ne_true (e.signals.1.symm.trans u.2)
      by_cases l : j<4
      · exact (step s).silent j l
      rw [show j=4+(j-4) by omega,run_add,(step s).eq]
      have r : seed (advance (n,x))=seed (n,pass x) := by
        rw [seed,word_step s]
        exact congrArg (state 0) (carry e.signals.1 n)
      rw [r]
      exact ih _ (by omega) _ _ e.step
  rintro ⟨t,z⟩
  exact a _ _ h t z

end Rule30.Watched.Control.Edge
