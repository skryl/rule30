import Rule30.QuickStopCadenceDuplexSource
import Rule30.QuickStopFreeMapFixed

/-! The stationary detector sees only 11101 at site 3. A reported halt follows the first empty command with latency determined by just the first input bit. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Duplex

open Port.Queue (Stable quiet)

def launch (a b : Bool) := if a then if b then 32 else 28 else 36
def lag (a : Bool) := if a then 285 else 406

theorem alarm_of {x : Row} {z n : Nat} (a : Primed x) (u : Upper x (27+11*n) z)
    (v : clear z n=true ∧ choose (sample (Port.raw z n))=2) :
    Map.Loss x (11*n+32) := by
  refine Map.loss a (a.positive u (by decide) v.1 (by rw [v.2];decide)) ?_
  rw [arrival,choice,delay,a.prefix u (by decide) v.1 (Nat.le_refl n),v.2]
  omega

set_option maxRecDepth 7000
set_option maxHeartbeats 14000000

theorem finish {a b : Bool} (h : a=true ∨ b=false) :
    Map.Loss (board a b) (empty a b+lag a) := by
  have q : empty a b+lag a=11*launch a b+32 := by
    cases a <;> cases b <;> first | rfl | simp at h
  rw [q]
  apply alarm_of (init a b) (east _ _)
  cases a <;> cases b <;> first | decide +kernel | simp at h

theorem silent : Stable (board false true) :=
  quiet (init false true) (east _ _) (n:=54) (i:=0) (by decide +kernel)

theorem quiet_run (t : Nat) : ¬reports (board false true) t := by
  intro h
  obtain ⟨j,p,_⟩ := (init false true).armed.exact_word.mp h
  have r := (init false true).armed.exact_stop.1.mpr ⟨j,p.1⟩
  exact r ⟨0,fun i _ => by rw [silent,silent,period]⟩

theorem autonomous (a b : Bool) :
    (∃ t,reports (board a b) t) ↔ Halts CTS.next CTS.halted (start a b) := by
  rw [halts]
  constructor
  · rintro ⟨t,q⟩
    cases a <;> cases b <;> simp
    exact quiet_run t q
  exact fun h => ⟨_,((finish h).2.1 _).mpr rfl⟩

end Rule30.Quick.Stop.Free.Port.Cadence.Duplex
