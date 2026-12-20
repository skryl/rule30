import Rule30.GridRevisitPhaseForkCheck
import Rule30.GridRevisitPhaseForkTape

/-!
First-query search and payload delivery as genuine Rule 30 states.
The answer is carried by a low or high pulse at the standard phase-24
controller port. Nothing reads the arrival time to select that state.
-/
namespace Rule30.Grid.Revisit.PhaseCounter.Fork
open HiddenFollow HiddenFollow.Phase
open Pair (Bits)
open Ruler (frame)
open Bridge (Arrival)

theorem verified : Verified := fun b s => ⟨_,b.checked s⟩

theorem active (j : Int) (x : Row) (w : Bits) {q : Bits} {k : Nat} (h : Delay.Latch.First q k) :
    Arrival (launch j x q w) j 24 (if w k then .low else .high)
      (11826+9180*k+(if w k then 0 else 12)) :=
  (loaded j x q w).read verified h

theorem absent (j : Int) (x : Row) (w : Bits) {q : Bits} (h : ∀i,q i=false) (t : Nat) :
    Border (frame (launch j x q w) t) j (24+t) :=
  quiet verified j x w h t

end Rule30.Grid.Revisit.PhaseCounter.Fork
