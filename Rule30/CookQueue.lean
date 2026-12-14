import Rule30.CookReturn
import Rule30.CompassRingWindow
import Rule30.CompassQueueBoundary

/-!
The two queue encoders vary only the initial phase of a recurrent
moving trajectory (for Queue, fix the program). All inputs therefore
have exactly the same freely translated spatial and temporal factors.
-/
namespace Rule30.Cook
open Rotor.Front.Pair.Compass
open CTS (Program initial next)
open Ruler (frame)
open Pulse (Word)

theorem queue (p : Program) (m : Marker) (u v : Word) :
    m.eventually ((Queue.code p).row u) ↔ m.eventually ((Queue.code p).row v) := by
  rw [Queue.encoded,Queue.encoded,Queue.prepared,Queue.prepared]
  have h : ∀ j>Queue.stop p, (Queue.panel p).e.seed j=false := HeadSplit.above _ _
  exact m.phases (blank _ _ h) (Nat.zero_le _) (Nat.zero_le _)

theorem pilotReturns : Returns HeadPilot.seed 0 := by
  apply ofTail HeadPilot.seed (-1) 0 26 (by decide)
  intro j h
  rw [Ruler.origin]
  exact HeadPilot.reset j (by omega)

theorem ring (m : Marker) (u v : Word) :
    m.eventually (Ring.code.row u) ↔ m.eventually (Ring.code.row v) := by
  rw [Ring.encoded,Ring.encoded,Ring.row,Ring.row,HeadPilot.live,HeadPilot.live]
  exact m.phases pilotReturns (Nat.zero_le _) (Nat.zero_le _)

theorem noPilot (m : Marker) :
    ¬ (∀ w, Halts next Plan.pilot.marked (initial Plan.pilot.prog w) ↔
        m.eventually (Ring.code.row w)) := by
  intro h
  apply Ring.miss
  exact (h _).mpr ((ring m _ _).mp ((h _).mp Ring.hit))

theorem noRepeatOne (m : Marker) :
    ¬ (∀ w, Halts next CTS.halted (initial Queue.repeatOne w) ↔
        m.eventually ((Queue.code Queue.repeatOne).row w)) := by
  intro h
  apply Queue.diverges
  exact (h _).mpr ((queue _ m _ _).mp ((h _).mp Queue.finishes))

end Rule30.Cook
