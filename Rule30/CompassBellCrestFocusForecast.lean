import Rule30.CompassBellCrestFocusWarning

namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Blind

def Quiet (x : Row) (b : Int) (t : Nat) := ∀ i<t,¬hit (run x i) b
def signal (t : Nat) := bits (reference (t%13))

variable {x : Row} {b : Int} {t : Nat} {v : Nat × Nat}

private theorem agree (n k i : Nat) (e : n%2^(i+1)=k%2^(i+1)) : n.testBit i=k.testBit i := by
  have q := congrArg (fun x => Nat.testBit x i) e
  simpa only [Nat.testBit_mod_two_pow,decide_eq_true (Nat.lt_succ_self i),Bool.true_and] using q

theorem Start.phase (h : Start x b) (p : Quiet x b t) (e : hit (run x t) b) : t%13=11 := by
  obtain ⟨v,w⟩ := stateAt h p
  have f := w.ok
  rw [good,Bool.and_eq_true] at f
  have q := f.1
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at q
  rcases q.1.1.1 with l|l
  · exact l
  rw [←w.2.2,event,show clock (t%13)=clock t by simp [clock],←w.1.current] at l
  rw [e.1,show (read (run x t) b).1=true from e.2] at l
  contradiction

theorem Start.warn {d : Nat} (h : Start x b) (p : Quiet x b (t+d+1)) (l : d≤11) :
    ∃ v,State (run x t) b t v ∧ d<v.2 := by
  obtain ⟨v,w⟩ := stateAt (t:=t) h (fun i m => p _ (by omega))
  refine ⟨v,w,Nat.lt_of_not_ge ?_⟩
  intro r
  obtain ⟨i,a,u⟩ := w.forced (by omega)
  rw [←run_add] at u
  exact p _ (by omega) u

theorem Start.one (h : Start x b) (p : Quiet x b (t+5)) :
    run x t (b+1)=(signal t).1 := by
  obtain ⟨v,w,r⟩ := h.warn (d:=4) (t:=t) p (by decide)
  have f := w.ok
  simp only [good,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at f
  have g := f.1.2.resolve_left (by omega)
  change (read (run x t) b).1=_
  rw [w.2.2]
  unfold expected at g
  exact agree _ _ 0 (by change v.1%2=reference (t%13)%2;omega)

theorem Start.two (h : Start x b) (p : Quiet x b (t+6)) :
    run x t (b+2)=(signal t).2.1 := by
  obtain ⟨v,w,r⟩ := h.warn (d:=5) (t:=t) p (by decide)
  have f := w.ok
  simp only [good,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at f
  have g := f.1.1.2.resolve_left (by omega)
  change (read (run x t) b).2.1=_
  rw [w.2.2]
  exact (agrees _ _ g).2

theorem Start.three (h : Start x b) (p : Quiet x b (t+12)) (u : t%13≠3) :
    run x t (b+3)=(signal t).2.2.1 := by
  obtain ⟨v,w,r⟩ := h.warn (d:=11) (t:=t) p (by decide)
  have f := w.ok
  simp only [good,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at f
  have g := f.1.1.1.2.resolve_left (by omega)
  change (read (run x t) b).2.2.1=_
  rw [w.2.2]
  exact agree _ _ 2 (by change v.1%8=reference (t%13)%8;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Blind
