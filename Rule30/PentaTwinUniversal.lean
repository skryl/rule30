import Rule30.PentaTwinSchedule
import Rule30.DoubleRelayBobbinUniversal
import Rule30.TwoCM

/-! The same binary schedule serves every finite program and
configuration, using the fixed two-counter interpreter. The calendar
does not refer to the source instance or even its padded length. -/
namespace Rule30.Penta.Twin.Universal
set_option Elab.async false
open HiddenTile.Ivy.Fifo (line)
open DoubleRelay.Bobbin.Universal (program initial fixed)

variable (d : Timing program) (wide : 20*d.F ≤ d.A)
variable {m : Nat} (p : Counter.Program (Fin m)) (s : Two.Config (Fin m))

def tape := install d (initial p s)
def table := Binary.source d.P
def tick (j : Nat) := date d 1 j

theorem live (t : Nat) : line (table d) (tape d p s) t ≠ [] :=
  scheduled_live d (initial p s) (fits _ _) t

include wide in
theorem correct :
    (∃ j, (line (table d) (tape d p s) (tick d j)).head?=some true) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (universal_calendar d wide (initial p s)).trans (fixed p s)

include wide in
theorem retry (service : Nat → Prop) (cofinal : ∀n,∃j,n≤j ∧ service j) (cut : Nat) :
    (∃ j, cut≤j ∧ service j ∧ (line (table d) (tape d p s) (tick d j)).head?=some true) ↔
      Halts (Two.step p) (Two.stopped p) s :=
  (scheduled_retry d wide (initial p s) (fits _ _) service cofinal cut).trans (fixed p s)

def cm (a : Two.CM.Table) (v : Two.CM.State) :=
  tape d (Two.CM.program a) (Two.CM.start a v)

include wide in
theorem terminates (a : Two.CM.Table) (v : Two.CM.State) :
    (∃ j, (line (table d) (cm d a v) (tick d j)).head?=some true) ↔ Two.CM.Terminates a v :=
  (correct d wide _ _).trans ((Two.CM.correct a v).trans (Two.CM.partialRun a v))

include wide in
theorem cofinal (a : Two.CM.Table) (v : Two.CM.State) (service : Nat → Prop)
    (available : ∀n,∃j,n≤j ∧ service j) (cut : Nat) :
    (∃ j, cut≤j ∧ service j ∧ (line (table d) (cm d a v) (tick d j)).head?=some true) ↔
      Two.CM.Terminates a v :=
  (retry d wide _ _ service available cut).trans
    ((Two.CM.correct a v).trans (Two.CM.partialRun a v))

include wide in
theorem permanent (a : Two.CM.Table) (v : Two.CM.State) :
    (∃ i, ∀ j, i≤j → (line (table d) (cm d a v) (tick d j)).head?=some true) ↔
      Two.CM.Terminates a v :=
  (steady d wide (initial (Two.CM.program a) (Two.CM.start a v))).trans
    ((fixed _ _).trans ((Two.CM.correct a v).trans (Two.CM.partialRun a v)))

end Rule30.Penta.Twin.Universal
