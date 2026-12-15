import Rule30.CompassGrowthCounterRaceSelectImpact

/-!
At the downstream socket itself, force only the computed selector
cell. Whenever the competing amount is large enough, the actual
arrival verdict follows that replacement for both choices.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select
open Queue.Flare (terminal)
open Stop (detector)

def press (y : Nat) (v : Bool) (z : Row) :=
  Growth.replace (run z (clock y)) (terminal (number y)) v

theorem causal {x y : Nat} (h : y≤x) (b v : Bool) :
    detector.eventually (press y v (board x y b)) ↔ v=false := by
  have e := impact h (Nat.le_refl _) b v
  rw [edit,socketAt,Nat.sub_self,spin,and_iff_right h] at e
  exact e

end Rule30.Rotor.Front.Pair.Compass.Growth.Counter.Line.Rates.Race.Select
