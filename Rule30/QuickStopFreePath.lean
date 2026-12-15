import Rule30.QuickStopFreeReplay

/-! Finite certificates can specify any number of actual
unsuccessful trials followed by a trigger or a stable entrance.
No values are supplied after the initial row. -/
namespace Rule30.Quick.Stop.Free.Port

def raw (z : Nat) : Nat → Nat
  | 0 => z
  | i+1 => advance (raw z i)

def clear (z : Nat) : Nat → Bool
  | 0 => true
  | i+1 => clear z i && decide (choose (sample (raw z i))=0)

variable {x : Row} {w z k : Nat}

theorem Primed.path (a : Primed x) (u : Upper x (w+11*k) z)
    (l : 27≤w) (e : clear z k=true) :
    Primed (run x (11*k)) ∧ Upper (run x (11*k)) w (raw z k) ∧
      ∀ j<k,issued x j=false := by
  induction k generalizing w with
  | zero => exact ⟨a,u,fun j h => by omega⟩
  | succ k ih =>
    rw [clear,Bool.and_eq_true,decide_eq_true_eq] at e
    rw [show w+11*(k+1)=w+11+11*k by omega] at u
    obtain ⟨g,v,p⟩ := ih u (by omega) e.1
    have m : delay (run x (11*k))=0 := by
      rw [delay,v.read (by omega),e.2]
    rw [Nat.mul_succ,run_add]
    refine ⟨g.reset m,g.replay v,?_⟩
    intro j h
    by_cases t : j=k
    · subst j
      rw [issued,choice,m]
      decide
    exact p _ (by omega)

theorem Primed.prefix (a : Primed x) (u : Upper x (w+11*k) z)
    (l : 27≤w) (e : clear z k=true) {j : Nat} (s : j≤k) :
    operand (run x (11*j))=sample (raw z j) := by
  have h : clear z j=true := by
    induction k with
    | zero => rw [show j=0 by omega];rfl
    | succ k ih =>
      by_cases q : j=k+1
      · rw [q];exact e
      rw [clear,Bool.and_eq_true] at e
      exact ih (fun i h => u i (by omega)) e.1 (by omega)
  exact (a.path (w:=w) (fun i v => u i (by omega)) l h).2.1.read l

theorem Primed.positive (a : Primed x) (u : Upper x (w+11*k) z)
    (l : 27≤w) (e : clear z k=true) (y : choose (sample (raw z k))≠0) :
    First (issued x) k := by
  refine ⟨?_,(a.path u l e).2.2⟩
  rw [issued,choice,delay,a.prefix u l e (Nat.le_refl k)]
  exact decide_eq_true y

set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

def lateSeed : Nat := 0x21a5a8e
def late := seedRow lateSeed

theorem late_ready : Primed late := init (by decide)

theorem history : clear lateSeed 123=true ∧ sample (raw lateSeed 123)=125 := by
  decide +kernel

theorem late_first : First (issued late) 123 :=
  late_ready.positive (w:=27) (east _ _) (by decide) history.1 (by rw [history.2];decide)

theorem late_response : arrival late 123=1385 := by
  rw [arrival,choice,delay,late_ready.prefix (w:=27) (east _ _) (by decide)
    history.1 (Nat.le_refl _),history.2]
  decide

theorem late_break :
    (∀ t<1385,run late t 3=idle t) ∧
    (∀ t,reports late t ↔ t=1385) ∧
    (∀ t,1385≤t → ∃ d,d<34 ∧ run late (t+d) 3≠run late (t+d+11) 3) := by
  rw [←late_response]
  exact late_ready.break_at late_first

end Rule30.Quick.Stop.Free.Port
