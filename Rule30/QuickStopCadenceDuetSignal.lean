import Rule30.QuickStopCadenceDuetSource
import Rule30.QuickStopFreeMapFixed

/-! The stationary detector sees only 11101 at site 3. A reported halt follows the first empty command with latency verified for each input separately. -/
namespace Rule30.Quick.Stop.Free.Port.Cadence.Duet

open Port.Queue (Stable quiet)

def launch (a b : Bool) := if a && b then 39 else 13
def lag (a b : Bool) := if a then if b then 395 else 142 else 153

set_option maxRecDepth 7000
set_option maxHeartbeats 14000000

theorem finish {a b : Bool} (h : a=true ∨ b=false) :
    Map.Loss (board a b) (empty a b+lag a b) := by
  have q : empty a b+lag a b=11*launch a b+32 := by
    cases a <;> cases b <;> first | rfl | simp at h
  rw [q]
  apply Duplex.alarm_of (init a b) (east _ _)
  cases a <;> cases b <;> first | decide +kernel | simp at h

theorem silent : Stable (board false true) :=
  quiet (init false true) (east _ _) (n:=72) (i:=14) (by decide +kernel)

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

end Rule30.Quick.Stop.Free.Port.Cadence.Duet
