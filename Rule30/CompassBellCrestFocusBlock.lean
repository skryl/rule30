import Rule30.CompassBellCrestFocusForecast

/-!
The interface is valid for every continuation at sites six and up.
There is no assumption on a period number, an eastern launch,
the answer bit, or the input to an emulated computation.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Blind

def gate (x : Row) (b : Int) (j : Nat) := run x (13*j+10) (b+2)

variable {x : Row} {b : Int} {t j : Nat}

theorem Quiet.shorten (p : Quiet x b t) (l : j≤t) : Quiet x b j :=
  fun i e => p _ (by omega)

theorem Start.extend (h : Start x b) (p : Quiet x b (13*j)) (l : t≤13*j+11) :
    Quiet x b t := by
  induction t with
  | zero => exact fun i e => by omega
  | succ t ih =>
    have q := ih (by omega)
    intro i u r
    by_cases m : i<13*j
    · exact p _ m r
    have w := h.phase (q.shorten (show i≤t by omega)) r
    omega

theorem Start.contact (h : Start x b) (p : Quiet x b (13*j)) :
    run x (13*j+10) b=false ∧ run x (13*j+10) (b+1)=false ∧
      run x (13*j+11) b=false := by
  have q := h.extend p (t:=13*j+11) (by omega)
  obtain ⟨_,u⟩ := stateAt h (q.shorten (show 13*j+10≤13*j+11 by omega))
  obtain ⟨_,v⟩ := stateAt h q
  have a := u.1.current
  rw [clock,show (13*j+10)%13=10 by omega] at a
  have z : run x (13*j+10) b=false := a
  refine ⟨z,Bool.eq_false_iff.mpr (fun e => q _ (Nat.lt_succ_self _) ⟨z,e⟩),?_⟩
  rw [v.1.current,clock,show (13*j+11)%13=11 by omega]
  decide +kernel

theorem Start.test (h : Start x b) (p : Quiet x b (13*j)) :
    hit (run x (13*j+11)) b ↔ gate x b j=true := by
  obtain ⟨a,u,v⟩ := h.contact p
  rw [hit,v,eq_self_iff_true,true_and,run,Rule30.step,Int.add_sub_cancel,a,u,
    show b+1+1=b+2 by omega]
  simp [localRule,gate]

theorem Start.block (h : Start x b) (j : Nat) :
    Quiet x b (13*(j+1)) ↔ Quiet x b (13*j) ∧ gate x b j=false := by
  constructor
  · intro p
    have e := p.shorten (show 13*j≤13*(j+1) by omega)
    exact ⟨e,Bool.eq_false_iff.mpr (fun r => p _ (by omega) ((h.test e).mpr r))⟩
  rintro ⟨p,e⟩
  have q := h.extend p (t:=13*j+11) (by omega)
  have s : Quiet x b (13*j+12) := by
    intro i l r
    rcases (show i<13*j+11 ∨ i=13*j+11 by omega) with l|rfl
    · exact q _ l r
    rw [(h.test p).mp r] at e
    contradiction
  intro i l r
  rcases (show i<13*j+12 ∨ i=13*j+12 by omega) with l|rfl
  · exact s _ l r
  have := h.phase s r
  omega

theorem Start.scan (h : Start x b) (j : Nat) :
    Quiet x b (13*j) ↔ ∀ i<j,gate x b i=false := by
  induction j with
  | zero => simp [Quiet]
  | succ j ih =>
    rw [h.block,ih]
    exact ⟨fun ⟨f,g⟩ i l => by
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ l) with l|rfl
      · exact f _ l
      exact g,fun f => ⟨fun i l => f _ (by omega),f _ (by omega)⟩⟩

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Compare.Blind
