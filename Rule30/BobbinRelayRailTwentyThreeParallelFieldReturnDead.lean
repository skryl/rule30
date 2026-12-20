import Rule30.BobbinRelayRailTwentyThreeParallelFieldReturnGraph

/-!
Every edge outside the table dies in at most 33 further cells.
The recursion considers both bit choices at each such cell and
stops only when the cell fails to return after two pulses.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Return
open RingScan Carry
open Fifteen Branch Pick Short Twin Stage Growth
open Shadow.Control Counter
open Ripple (history)
set_option maxHeartbeats 30000000
set_option maxRecDepth 18000
set_option Elab.async false
set_option exponentiation.threshold 2048

variable {x y : Tape} {u v : Trace} {l j i k : Nat} {b : Bool}

theorem check : ∀r : Index,∀b : Bool,correct r b=true := by
  decide +kernel

theorem progress {r : Index}
    (h : viable 33 (Profile.cross (doubled (label r)) b)=true) :
    ∃q, route r b=some q := by
  have f := check r b
  cases e : route r b with
  | none => simp [correct,e,h] at f
  | some q => exact ⟨q,rfl⟩

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.TwentyThree.ArrayBit.Parallel.Field.Return
