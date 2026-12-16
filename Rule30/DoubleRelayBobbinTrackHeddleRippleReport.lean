import Rule30.DoubleRelayBobbinTrackHeddleRippleGate

/-! Timing of the stationary contact. The first non-waiting pair at
turn n produces the first high registered value on turn n+3. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle.Ripple
open Center.Reverse (word short)
open Switch (Cell)
set_option Elab.async false
set_option maxHeartbeats 850000
set_option maxRecDepth 1900

variable {x : Row} {n : Nat}

theorem Launch.trace (h : Launch x) (t : Nat) : sample x t=rising t := by
  obtain ⟨q,p⟩ := sentStrip h.1 h.2
  by_cases l : t<33
  · exact p t l
  have e := q.trace (t-33)
  rw [sample,←run_add,show 33+(t-33)=t by omega,Hold.out,
    show (t-33)%11=t%11 by omega] at e
  rw [sample,rising,if_neg (by omega),if_neg (by omega)]
  exact e

theorem Guard.quiet (h : Guard x) (i : Nat) (l : i<22) :
    sample x i=Hold.out false i := by
  by_cases u : i<11
  · exact h.step.1 i u
  have r := h.step.2
  have e : sample (run x 11) (i-11)=Hold.out false (i-11) := by
    split at r
    · rw [r.trace,rising,if_pos (by omega)]
    exact r.step.1 _ (by omega)
  rw [sample,←run_add,show 11+(i-11)=i by omega,Hold.out,
    show (i-11)%11=i%11 by omega] at e
  exact e

theorem Guard.low (h : Guard x) :
    x 2=false ∧ run x 11 2=false ∧ run x 22 2=false := by
  have e := h.step.2
  refine ⟨h.quiet 0 (by decide),h.quiet 11 (by decide),?_⟩
  rw [show 22=11+11 by decide,run_add]
  split at e
  · exact e.trace 11
  exact e.quiet 11 (by decide)

/-- The one-bit contact a turn after the two physical reads. -/
theorem Guard.signal (h : Guard x) : run x 11 14=fired x := by
  have p := h.step.2
  split at p
  · next g =>
    have w : word (run x 11) 0 15=0x597a := List.mem_singleton.mp p.2
    rw [g]
    exact (Center.word_bit (run x 11) 0 (by decide : 14<15)).symm.trans (by rw [w];decide)
  next g =>
    have w : word (run x 11) 0 17=0x997a := List.mem_singleton.mp p.2
    rw [show fired x=false by simpa using g]
    exact (Center.word_bit (run x 11) 0 (by decide : 14<17)).symm.trans (by rw [w];decide)

/-- No east-side hypothesis after the turn is required. -/
theorem Guard.transfer (h : Guard x) : run x 33 2=fired x := by
  have e := h.step.2
  rw [show 33=11+22 by decide,run_add]
  split at e
  · next g => rw [g];exact e.trace 22
  next g => rw [show fired x=false by simpa using g];exact e.low.2.2

def visit (x : Row) (n : Nat) := run x (11*n)

def First (x : Row) (n : Nat) :=
  (∀i<n,fired (visit x i)=false) ∧ fired (visit x n)=true

def High (x : Row) (n : Nat) :=
  (∀i<n,visit x i 2=false) ∧ visit x n 2=true

theorem nextVisit (x : Row) (n : Nat) : visit x (n+1)=run (visit x n) 11 := by
  rw [visit,visit,←run_add,show 11*(n+1)=11*n+11 by omega]

theorem later (x : Row) (n : Nat) : visit x (n+3)=run (visit x n) 33 := by
  rw [visit,visit,←run_add,show 11*(n+3)=11*n+33 by omega]

theorem Guard.through (h : Guard x) (p : ∀i<n,fired (visit x i)=false) :
    Guard (visit x n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    have g := (ih (fun i l => p i (by omega))).step.2
    simp only [p n (by omega),Bool.false_eq_true,if_false] at g
    rw [nextVisit];exact g

/-- The public column identifies which physical contacts were still
live before any given return. -/
theorem Guard.silent (h : Guard x) :
    (∀i<n,fired (visit x i)=false) ↔ ∀i<n+3,visit x i 2=false := by
  constructor
  · intro p i l
    by_cases k : i<n
    · exact (h.through (n:=i) (fun j u => p j (by omega))).low.1
    obtain ⟨a,b,c⟩ := (h.through p).low
    rcases (show i=n ∨ i=n+1 ∨ i=n+2 by omega) with rfl|rfl|rfl
    · exact a
    · rw [nextVisit];exact b
    rw [show n+2=n+1+1 by omega,nextVisit,nextVisit,←run_add]
    exact c
  intro p
  induction n with
  | zero => intro i l;omega
  | succ n ih =>
    have q := ih (fun i l => p i (by omega))
    intro i l
    by_cases k : i<n
    · exact q i k
    rw [show i=n by omega,←(h.through q).transfer,←later]
    exact p _ (by omega)

theorem Guard.first (h : Guard x) : First x n ↔ High x (n+3) := by
  constructor
  · rintro ⟨p,q⟩
    exact ⟨h.silent.mp p,by rw [later,(h.through p).transfer,q]⟩
  rintro ⟨p,q⟩
  have d := h.silent.mpr p
  exact ⟨d,by rw [←(h.through d).transfer,←later,q]⟩

end Rule30.DoubleRelay.Bobbin.Track.Heddle.Ripple
