import Rule30.PentaChorusTwin
import Rule30.PentaPulse

/-! Each fixed public appointment uses a separate finite installation.
This is a family of many Rule 30 orbits. It does not yet provide a
single row that raises the first alarm at an unknown appointment. -/
namespace Rule30.Penta.Chorus
open Rotor.Front.Pair.Compass.Queue.Flare
open HiddenTile.Ivy.Fifo (line)
set_option Elab.async false

variable (p : Two.CM.Table) (s : Two.CM.State) (j r : Nat)

def time := budget (Pulse.tick j) r Pulse.timing.P
def installationAt := installation (Pulse.input p s) (Pulse.tick j) r false Pulse.timing.P
def flag := (line Pulse.source (Pulse.input p s) (Pulse.tick j)).head?=some true

theorem result : Report (installationAt p s j r) (time j r) (flag p s j) :=
  test (Pulse.input p s) (Pulse.tick j) r false Pulse.timing.P

theorem uniform (q : Two.CM.Table) (v : Two.CM.State) {t : Nat} (l : t<deadline (time j r)) :
    run (installationAt p s j r) t 2=run (installationAt q v j r) t 2 :=
  (result p s j r).same (result q v j r) l

theorem detects : Column.detects (installationAt p s j r) ↔ flag p s j :=
  (result p s j r).detects

theorem sample : run (installationAt p s j r) (deadline (time j r)) 2=false ↔ flag p s j :=
  (result p s j r).atTime

variable (rounds : Nat → Nat)

theorem fixed :
    (∃ j, Column.detects (installationAt p s j (rounds j))) ↔ Two.CM.Terminates p s := by
  simp only [detects]
  exact Pulse.terminates p s

theorem readAt :
    (∃ j, run (installationAt p s j (rounds j)) (deadline (time j (rounds j))) 2=false) ↔
      Two.CM.Terminates p s := by
  simp only [sample]
  exact Pulse.terminates p s

theorem cofinal (service : Nat → Prop) (available : ∀i,∃j,i≤j ∧ service j) (cut : Nat) :
    (∃ j, cut≤j ∧ service j ∧ Column.detects (installationAt p s j (rounds j))) ↔
      Two.CM.Terminates p s := by
  simp only [detects]
  exact Pulse.retry p s service available cut

theorem permanent :
    (∃ i, ∀ j, i≤j → Column.detects (installationAt p s j (rounds j))) ↔ Two.CM.Terminates p s := by
  simp only [detects]
  exact Pulse.permanent p s

theorem silent (h : ¬Two.CM.Terminates p s) (u : Nat) :
    run (installationAt p s j r) u 2=Column.Heartbeat.high 0 u := by
  apply (result p s j r).forever
  exact fun f => h ((Pulse.terminates p s).mp ⟨j,f⟩)

end Rule30.Penta.Chorus
