import Rule30.HiddenTileHollyTogglePeriod

/-! An independent copy of the generated admission is visible ten ticks
before the writable cell, four sites to its east. This needs only the
packet at the start of the ten spins. -/
namespace Rule30.HiddenTile.Holly.Home.Toggle
open Ivy.Bud (Stored)
open Recurrent (frame)
open Fir (view view_run)

theorem previewBit (i : Value) :
    8 ≤ startWidth i ∧
    ((startWord i).testBit 5 ^^
      ((startWord i).testBit 6 || (startWord i).testBit 7)) = native i := by
  decide +revert +kernel

set_option maxRecDepth 7000 in
theorem preview {x y : Row} {i : Value} (g : Packet x (gate y) i) :
    run x 131 (-54) = native i := by
  have r : Stored (frame x 10) (batch [338699] (batch second y)) (startWidth i) (startWord i) :=
    route guards.1 g (firstPath i)
  obtain ⟨l,h⟩ := previewBit i
  rw [r.word 5 (by omega),r.word 6 (by omega),r.word 7 (by omega)] at h
  exact h

theorem Round.early {x y : Row} {o : Op} {i : Value}
    (g : Round x i o y) : run x 66977 1188 = o i := by
  have e := preview (y:=endTape y) g.sent
  rw [view_run,←run_add,view,atPin] at e
  exact e

end Rule30.HiddenTile.Holly.Home.Toggle
