import Rule30.ForwardLoomBeaconDiagnostic

/-! All-time stationary outcomes of separate one-site tests at the
first occupied job. Later jobs are allowed throughout. -/
namespace Rule30.ForwardLoom.Beacon
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry

def reversal (n : Nat) := 116+104*n+1677*depth n
def early (n : Nat) := 90+104*n+1677*depth n

variable {x : Row} {n : Nat}

theorem Preset.veto (h : Preset x n true) :
    Stable (testRun x n 0 44) ∧ Stable (testRun x n 1 49) ∧ Stable (testRun x n 98 135) := by
  refine ⟨h.1.unbroken (by decide) (by decide) h.writerOff.2,
    h.1.unbroken (by decide) (by decide) h.ruleOff.2,?_⟩
  apply h.1.unbroken (r:=0) (by decide) (by decide)
  have e := h.childOff
  rw [post,answer,position,show age (some true)=98 from rfl,
    show site n+37+↑(98:Nat)=site n+135 by omega] at e
  exact e

theorem Preset.raise (h : Preset x n false) :
    FailedAt (testRun x n 0 44) (reversal n) ∧
    FailedAt (testRun x n 6 43) (reversal n) ∧
    FailedAt (testRun x n 6 42) (reversal n) ∧
    FailedAt (testRun x n 0 20) (early n) := by
  have u : epoch n+0+6+lag n 109+1=reversal n := by unfold lag epoch reversal;omega
  have t : epoch n+6+0+lag n 109+1=reversal n := by omega
  have b : epoch n+0+6+lag n 83+1=early n := by unfold lag epoch early;omega
  have r : Sent (run (edit x n 6 43) 0) n 109 := by
    have e := h.childOn
    rw [post,answer,position,show age (some false)=6 from rfl,
      show site n+37+↑(6:Nat)=site n+43 by omega] at e
    exact e
  have m : Sent (run (edit x n 6 42) 0) n 109 := h.inlet.adjacent
  refine ⟨?_,?_,?_,?_⟩
  · rw [←u];exact h.1.changed (by decide) (by decide) h.writerOn.2 (by decide)
  · rw [←t];exact h.1.changed (by decide) (by decide) r (by decide)
  · rw [←t];exact h.1.changed (by decide) (by decide) m (by decide)
  · rw [←b];exact h.1.changed (by decide) (by decide) h.switchOn (by decide)

end Rule30.ForwardLoom.Beacon
