import Rule30.BobbinRelayRailFifteenBranchPickFlipCycleBumpSet
import Rule30.BobbinRelayRailFifteenBranchPickFlipCycleBumpClear
import Rule30.BobbinRelayRailFifteenGrowthConditional

/-!
A direct unconditional increment has the same width and phase as
the conditional increment. It leaves the old marker bit in place.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip.Cycle.Bump
open RingScan Carry Shadow.Control Counter Short.Growth
set_option Elab.async false

variable {x : Tape} {n i : Nat} {b : Bool}

theorem base (h : At x n (mark b)) (v : Window x n 833 plate) :
    At x (n+833) (lead++line b 6) := by
  cases b
  · exact provenFor lastFive_ok (s:=pathClear) (w:=bits) h v checkedClear
  · exact provenFor lastFive_ok (s:=pathSet) (w:=bits) h v checkedSet

theorem across (h : At x n (line b i)) (v : Window x n 833 plate) :
    At x (n+833) (lead++line b (i+6)) := carryAll h v cycle base

theorem aligned (h : At x n (line b i)) (w : Window x n 917 (Shift.align plate)) :
    At x (n+917) (line b (i+7)) := Shift.finish w (across h)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Fifteen.Branch.Pick.Flip.Cycle.Bump
