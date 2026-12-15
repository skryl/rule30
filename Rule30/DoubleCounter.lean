import Rule30.DoubleEncoding
import Rule30.DoubleShortSharp
import Rule30.DoubleCompare
import Rule30.DoubleBroadcast
import Rule30.DoublePortWindow

/-!
A single orbit carries a 16-entry table, a phase and two signed
counters. The full row returns every 64 ticks. Both the spatial
and temporal coincidence detectors have exact, decidable languages.
-/
namespace Rule30.Double
open Mask (Table)

theorem simulates (m : Table) (s : State) (n : Nat) :
    run (encoder.row (input m s)) (64*n)=install m (iterateSource (Mask.step m) s n) := by
  rw [prepare,install,Compiler.forever]
  rfl

theorem spatial (m : Table) (s : State) :
    Halts (Mask.step m) done s ↔ both.eventually (encoder.row (input m s)) := by
  rw [prepare]
  exact (stored m).halts m s

theorem temporal (m : Table) (s : State) :
    Halts (Mask.step m) done s ↔ ∃ t, Stored.jointAt (warmEncoder.row (input m s)) t=true := by
  rw [prepare_warm]
  exact Stored.short_halt m s

theorem same_program (m : Table) (s : State) :
    run (warmEncoder.row (input m s)) 64=encoder.row (input m s) := by
  rw [prepare_warm,prepare,Stored.startup]

theorem decision (m : Table) (s : State) :
    Mask.jointAtOrAfter m s 0=true ↔ both.eventually (encoder.row (input m s)) := by
  rw [prepare]
  exact (stored m).decidable_alarm m s

end Rule30.Double
