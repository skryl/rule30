import Rule30.QuickStopFreePortRound

/-! The seven eastern cells are tested every eleven ticks
until they issue a signal. Each acceptable operand determines
its own 32- or 43-tick response. No later sample is required. -/
namespace Rule30.Quick.Stop.Free.Port

def choice (x : Row) (k : Nat) := delay (run x (11*k))
def issued (x : Row) (k : Nat) := decide (choice x k≠0)
def arrival (x : Row) (k : Nat) := 11*(k+choice x k)+10

variable {x : Row} {t k : Nat}

theorem Primed.visit (a : Primed x) (e : ∀ j<k,issued x j=false) :
    Primed (run x (11*k)) := by
  induction k with
  | zero => exact a
  | succ k ih =>
    have h := e k (by omega)
    simp only [issued,decide_eq_false_iff_not] at h
    rw [Nat.mul_succ,run_add]
    exact (ih (fun j l => e j (by omega))).reset (by change choice x k=0;omega)

theorem launch (e : First (issued x) k) :
    choice x k≠0 := of_decide_eq_true e.1

theorem duration_two (e : First (issued x) k) :
    arrival x k=11*k+32 ∨ arrival x k=11*k+43 := by
  have d : choice x k=0 ∨ choice x k=2 ∨ choice x k=3 := cases_delay _
  have y := launch e
  unfold arrival
  omega

theorem Primed.first (a : Primed x) (e : First (issued x) k) :
    First (trial x) (k+choice x k) := by
  have g := a.visit e.2
  have y (d : Nat) (l : d≤choice x k) :
      trial x (k+d)=decide (d=choice x k) := by
    rw [trial,Nat.mul_add,run_add]
    exact g.flight (launch e) l
  constructor
  · rw [y _ (by omega),decide_eq_true (by rfl)]
  intro j l
  by_cases h : j<k
  · exact (a.visit (k:=j) (fun i v => e.2 _ (by omega))).wait
  rw [show j=k+(j-k) by omega,y _ (by omega),decide_eq_false (by omega)]

theorem Primed.event (a : Primed x) :
    (∃ k,trial x k=true) ↔ ∃ j,issued x j=true := by
  constructor
  · rintro ⟨k,g⟩
    apply Classical.byContradiction
    intro b
    have v := a.visit (k:=k) (fun j _ => Bool.eq_false_iff.mpr (fun y => b ⟨_,y⟩))
    exact Bool.false_ne_true (v.wait.symm.trans g)
  intro h
  obtain ⟨k,e⟩ := earliest h
  exact ⟨_,(a.first e).1⟩

theorem Primed.exact (a : Primed x) :
    (¬recovers x ↔ ∃ j,issued x j=true) ∧
    (¬cyclic x ↔ ∃ j,issued x j=true) ∧
    (∀ s : Signal,s.alarm.eventually x ↔ ∃ j,issued x j=true) ∧
    (∀ t,reports x t ↔ ∃ k,First (issued x) k ∧ t=arrival x k) := by
  obtain ⟨g,h,_,q⟩ := a.armed.exact_stop
  refine ⟨g.trans a.event,h.trans a.event,fun s => (q s).trans a.event,?_⟩
  intro t
  constructor
  · intro v
    obtain ⟨j,r,_⟩ := a.armed.exact_word.mp v
    obtain ⟨k,e⟩ := earliest (a.event.mp ⟨j,r.1⟩)
    exact ⟨k,e,(a.armed.word (a.first e)).mp v⟩
  rintro ⟨k,e,u⟩
  exact (a.armed.word (a.first e)).mpr u

theorem Primed.break_at (a : Primed x) (e : First (issued x) k) :
    (∀ t<arrival x k,run x t 3=idle t) ∧
    (∀ t,reports x t ↔ t=arrival x k) ∧
    (∀ t,arrival x k≤t → ∃ d,d<34 ∧ run x (t+d) 3≠run x (t+d+11) 3) := by
  have m := a.first e
  exact ⟨(a.armed.loss m).2.2,fun _ => a.armed.word m,
    fun _ v => a.armed.irreversible m v⟩

end Rule30.Quick.Stop.Free.Port
