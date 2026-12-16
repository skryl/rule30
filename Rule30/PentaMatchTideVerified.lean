import Rule30.TideKernelSource
import Rule30.TideKernelCompute
import Rule30.FlareTidepoolMovie

/-! The four half-million-tick source observations are discharged
by ordinary Lean kernel proofs. No replay assumption remains. -/
namespace Rule30.Penta.Match.Tide
open Rotor.Front.Pair.Compass
open Queue.Flare
set_option Elab.async false

theorem checked : Checks 500491 := by
  constructor
  · intro b
    rw [checkNatural]
    cases b
    · exact TideKernel.stop.original
    exact TideKernel.loop.original
  intro b
  rw [checkToggled]
  cases b
  · exact TideKernel.stop.flipped
  exact TideKernel.loop.flipped

theorem verified (b : Bool) :
    (Column.detects (row 500491 b) ↔ Halts CTS.next CTS.halted (initial b)) ∧
    (Column.detects (switched 500491 b) ↔ ¬Column.detects (row 500491 b)) ∧
    (∀v, Column.Heartbeat.breaks (row 500491 b) v ↔ b=false ∧ 32532440=v) ∧
    (∀v, Column.Heartbeat.breaks (switched 500491 b) v ↔ b=true ∧ 32532440=97130+v) :=
  dual checked b

theorem liveClock : ∀v, run (row 500491 true) v 2=Column.Heartbeat.high 0 v :=
  quiet date.slot checked

theorem silenced : ∀v, run (switched 500491 false) v 2=Column.Heartbeat.high 0 v :=
  muted date checked

open Pin.Passage (movie Verdict)

/-- Every tick from initialization contributes to both detector tests.
The second trajectory is changed at one cell on tick 97,120 only. -/
theorem causal (b : Bool) :
    run (row 500491 b) 97120 16113098=b ∧
    Verdict (fun v => run (row 500491 b) v 2) (!b) 32532440 ∧
    Verdict (movie (row 500491 b) 97120 16113098) b 32532440 := by
  have c := contact date.slot b
  rw [measures.2.1] at c
  have h := Tidepool.movieRecord (data b) date.slot
  rw [checked.natural,measures.2.2] at h
  have e := date.movie (data b)
  rw [checked.toggled,measures.2.2,
    show 97128+Pin.shift 500491 6=16113098 by decide +kernel] at e
  exact ⟨c,h,e⟩

end Rule30.Penta.Match.Tide
