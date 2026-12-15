import Rule30.CompassBellCrestPivotActual
import Rule30.CompassBellCrestRise

/-!
The Rise grammar has the same population predicate. This identifies
what the selector decides and makes no assertion about the
correspondence of intermediate states.
-/
namespace Rule30.HiddenTile.Difference.Pivot
open Rotor.Front.Pair.Compass.Bell.Crest.Scan

def marked (w : List Bool) :=
  Halts CTS.next Rise.target.marked (CTS.initial Rise.target.prog (Rise.seed w))

theorem selected (a b : Bool) (w : List Bool) :
    run ((balanced a b).row w) (date w) (-9)=true ↔ marked w := by
  rw [(samples a b w).2.2,uneven,decide_eq_true_eq,marked,Rise.classification]

theorem conditional (a b : Bool) (w : List Bool) :
    detector.eventually ((balanced a b).row w) ↔
      (marked w ∧ b=true) ∨ (¬marked w ∧ a=true) := by
  rw [detects,marked,Rise.classification,answer,uneven]
  by_cases p : w.count true=w.count false <;> simp [p]

theorem rises (w : List Bool) :
    detector.eventually ((balanced false true).row w) ↔ marked w := by
  rw [conditional];simp

end Rule30.HiddenTile.Difference.Pivot
