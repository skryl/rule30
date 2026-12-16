import Rule30.TrackLyricWestClock

/-! Real-time semantics for the one-register reader. At every raw tick
only the current input bit and the register value are available.
The register holds its date between appointments. A positive report
freezes the date, yielding exactly one physical report. -/
namespace Rule30.TrackLyric.West.Clock
set_option Elab.async false
set_option maxHeartbeats 620000

def update (p : CTS.Program) (r t : Nat) (b : Bool) :=
  if r=t ∧ alarm p t b=false then next p t b else r

def register (p : CTS.Program) (T : Nat) (signal : Nat → Bool) : Nat → Nat
  | 0 => T
  | t+1 => update p (register p T signal t) t (signal t)

def rings (p : CTS.Program) (T : Nat) (signal : Nat → Bool) (t : Nat) :=
  register p T signal t=t ∧ alarm p t (signal t)=true

inductive visit (p : CTS.Program) (T : Nat) (signal : Nat → Bool) : Nat → Prop where
  | start : visit p T signal T
  | step {r : Nat} : visit p T signal r → alarm p r (signal r)=false →
      visit p T signal (next p r (signal r))

variable {p : CTS.Program} {T r s t : Nat} {signal : Nat → Bool}

theorem invariant (p : CTS.Program) (T : Nat) (signal : Nat → Bool) (t : Nat) :
    register p T signal t<t ∨ visit p T signal (register p T signal t) := by
  induction t with
  | zero => exact .inr .start
  | succ t ih =>
    rw [register,update]
    split
    · rename_i h
      right
      apply visit.step _ h.2
      rw [←h.1]
      exact ih.resolve_left (by omega)
    rcases ih with a|a
    · exact .inl (by omega)
    exact .inr a

theorem held (h : register p T signal s=r) (a : s≤t) (b : t≤r) :
    register p T signal t=r := by
  induction a with
  | refl => exact h
  | step _ ih =>
    rw [register,update,ih (by omega),if_neg (by omega)]

theorem exactVisit : register p T signal r=r ↔ visit p T signal r := by
  constructor
  · intro e
    have d := invariant p T signal r
    rw [e] at d
    exact d.resolve_left (Nat.lt_irrefl _)
  intro v
  induction v with
  | start => exact held (s:=0) rfl (Nat.zero_le _) (Nat.le_refl _)
  | @step r v e ih =>
    apply held (s:=r+1) _ (later p _ _) (Nat.le_refl _)
    rw [register,update,if_pos ⟨ih,e⟩]

theorem single (a : rings p T signal s) (b : rings p T signal t) : s=t := by
  have lock (r n : Nat) (d : rings p T signal r) (l : r≤n) : register p T signal n=r := by
    induction l with
    | refl => exact d.1
    | @step n h ih =>
      rw [register,update,ih]
      apply if_neg
      rintro ⟨rfl,e⟩
      rw [d.2] at e
      contradiction
  rcases Nat.le_total s t with d|d
  · exact (lock s t a d).symm.trans b.1
  exact a.1.symm.trans (lock t s b d)

theorem positive (a : rings p T signal t) : signal t=true ∧ check p t=true := by
  have h := a.2
  simp only [alarm,Bool.and_eq_true] at h
  exact h.symm

end Rule30.TrackLyric.West.Clock
