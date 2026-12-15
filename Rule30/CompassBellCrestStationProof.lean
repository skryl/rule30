import Rule30.CompassBellCrestStationPrefix

/-!
The actual detector checks the fixed sites 0 and 1 at every tick.
It uses neither the moving observation sites nor a launch schedule.
The two inputs share one three-command program. No program family
or halting result for arbitrary tapes is asserted here.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Station
open Queue.Tower.Sentry (finish)
open Watched.Control (First)
open Example (tri)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem first : First (line true) 3740 := by
  apply (covered true).checked (n:=374) (b:=true) (by decide)
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 8000000 in
theorem silent : ¬Watched.alarm.eventually (line false) := by
  apply (covered false).checked (n:=388) (b:=false) (by decide)
  decide +kernel

theorem intrinsic (b : Bool) :
    Watched.alarm.eventually (install.row (Example.input b)) ↔
      Halts CTS.next tri.marked (CTS.initial tri.prog (Example.input b)) := by
  rw [installed,Example.marked]
  cases b
  · exact iff_of_false silent (by decide)
  exact iff_of_true ⟨_,first.1⟩ rfl

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Station
