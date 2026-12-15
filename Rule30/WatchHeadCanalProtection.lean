import Rule30.WatchHeadCanalKey

/-! After dispatch an arbitrary later replacement of the whole
upper continuation cannot change first arrival. One more station
suffices to recover the full free-continuation packet. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal

variable {x y : Row} {b : Int} {t : Nat}

private theorem agree (a : ∀ i≤b, x i=y i) (r : Nat) (i : Int) (l : i+↑r≤b) :
    run x r i=run y r i := by
  induction r generalizing i with
  | zero => exact a _ (by omega)
  | succ r ih =>
    rw [run,run,Rule30.step,Rule30.step,ih _ (by omega),ih _ (by omega),ih _ (by omega)]

theorem Pulse.copy (h : Pulse x b) (a : ∀ i≤b+16, x i=y i) : Pulse y b := by
  constructor
  · intro i
    rw [←a _ (by omega),h.1]
  intro i l
  rw [←a _ (by omega)]
  exact h.2 i l

theorem Pulse.protect (h : Pulse x b) (n : Nat) (l : t≤129*n)
    (a : ∀ i≤b+104, run x t i=y i) :
    First y (b-41*↑n) (129*n-t) ∧ Pulse (run y (129*n-t)) (b-41*↑n) := by
  induction n generalizing x b t with
  | zero =>
    have e := h.copy (y:=y) (by
      intro i q
      rw [show t=0 by omega,run] at a
      exact a _ (by omega))
    simpa using e.arrival 0
  | succ n ih =>
    by_cases u : t≤129
    · let d := 129-t
      have f : Pulse (run y d) (b-41) := by
        have g := h.transfer.2
        rw [show 129=t+d by unfold d;omega,run_add] at g
        exact g.copy (fun i q => agree a d i (by unfold d;omega))
      have v := f.arrival n
      rw [show b-41*↑(n+1:Nat)=b-41-41*↑n by omega,
        show 129*(n+1)-t=d+129*n by unfold d;omega,run_add]
      refine ⟨⟨by rw [run_add];exact v.1.1,?_⟩,v.2⟩
      intro i q
      by_cases e : i<d
      · have w := (h.arrival (n+1)).1.2 (t+i) (by unfold d at e;omega)
        rw [run_add,show b-41*↑(n+1:Nat)=b-41-41*↑n by omega,hit,
          agree a i _ (by unfold d at e;omega),agree a i _ (by unfold d at e;omega)] at w
        exact w
      rw [show i=d+(i-d) by omega,run_add]
      exact v.1.2 _ (by omega)
    rw [show b-41*↑(n+1:Nat)=b-41-41*↑n by omega,
      show 129*(n+1)-t=129*n-(t-129) by omega]
    apply ih (t:=t-129) h.transfer.2 (by omega)
    intro i p
    rw [←run_add,show 129+(t-129)=t by omega]
    exact a _ (by omega)

theorem Pulse.outside (h : Pulse x b) (n : Nat) (l : t≤129*n) {j : Int}
    (q : b+104<j) (v : Bool) :
    First (trial (run x t) j v) (b-41*↑n) (129*n-t) :=
  (h.protect n l (fun i a => (if_neg (by omega : i≠j)).symm)).1

theorem Locked.protect (h : Locked x b t) (d : Nat)
    (a : ∀ i≤b+11, run x d i=y i) : Locked y b (t+d) := by
  have e : Locked (run x d) b (t+d) := by
    clear a
    induction d with
    | zero => exact h
    | succ d ih => exact ih.step.2
  obtain ⟨q,z,r,w⟩ := e
  refine ⟨?_,z,r,?_⟩
  · intro i
    rw [←a _ (by omega),q]
  intro i l
  rw [←a _ (by omega)]
  exact w _ l

theorem Locked.outside (h : Locked x b t) (d : Nat) {j : Int}
    (q : b+11<j) (v : Bool) : Off (trial (run x d) j v) b :=
  (h.protect d (fun i a => (if_neg (by omega : i≠j)).symm)).forever

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
