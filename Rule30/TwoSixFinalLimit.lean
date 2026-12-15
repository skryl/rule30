import Rule30.TwoSixFinalEdit
import Rule30.TwoSixAlertLimit

/-! The known tick-38 false positive on an actual nonhalting program
is silent forever with the mounted selector. A single live command
change, anywhere through the end of the bus, produces the opposite
result at the same absolute deadline. -/
namespace Rule30.Two.Six.Final
open Chain.Alert.Limit (table beginState)
open Rotor.Front.Pair.Compass.DoubleTape.Direction.Cascade.Alarm (detector)

def loop := task table beginState

theorem regression :
    ¬Halts (Two.step table) (Two.stopped table) beginState ∧
    Chain.Alert.detector.fires (run (Chain.Alert.input Chain.Alert.Limit.task) 38) ∧
    ¬detector.eventually (watch loop) := by
  refine ⟨Chain.Alert.Limit.never,(Chain.Alert.Limit.late 38 (by decide)).mpr rfl,fun h => ?_⟩
  exact Chain.Alert.Limit.never ⟨1,(machine table beginState).2.2.1.mp h⟩

theorem pivot (k : Nat) (l : k≤10) :
    let t := 1+8*k
    run (watch loop) t (1815-8*k)=false ∧
    (∀ r, t+r<1608 → ¬detector.fires (run (edit loop k true) r)) ∧
      detector.fires (run (edit loop k true) (1608-t)) := by
  have e : k≤Chain.size loop := l
  obtain ⟨_,a,b⟩ := edited loop e true
  have u : loop.answer=false := by decide +kernel
  have v : loop.alarm true=true := by decide +kernel
  have d : deadline loop=1608 := by decide +kernel
  rw [d] at a b
  have i : startAt loop=1814 := by decide +kernel
  have g := handoff loop e
  rw [u,i] at g
  exact ⟨g,a,b.mpr v⟩

end Rule30.Two.Six.Final
