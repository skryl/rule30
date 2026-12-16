import Rule30.CanalClimbRushSend
import Rule30.CanalClimbRush204
import Rule30.CanalClimbRush227
import Rule30.CanalClimbRush232

namespace Rule30.CanalClimb.Rush
open Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
open Packet CanalClimb.Return QueueVeto.Contact

variable {x : Row} {n : Nat}
set_option maxRecDepth 5000

def Seen (x : Row) (n t : Nat) :=
  Onset (three x 0) (403*n+t+1) ∧ Onset (two x 0) (403*n+t+14)

theorem report204 (h : Source x n 204) (hn : 0<n)
    (f : Has x (point n 204) 14 1) : Seen x n 648 := by
  have u := h.front hn f 0x2713 (by decide +kernel) (by decide +kernel)
  have a : At204.initial.holds (run x (16*n)) (edge n) :=
    ⟨39,by decide,h.window u⟩
  have g := verified h.left a At204.crossed
  rw [At204.size] at g
  exact h.alarm g.1 ⟨g.1.2.phase (by decide),g.2⟩ (by decide)

theorem report227 (c : Bool) (h : Source x n 227) (hn : 0<n)
    (f : Has x (point n 227) 9 (if c then 33 else 1)) : Seen x n 674 := by
  have u := h.front hn f 0x113 (by cases c <;> decide +kernel) (by decide +kernel)
  have a : At227.initial.holds (run x (16*n)) (edge n) :=
    ⟨34,by decide,h.window u⟩
  have g := verified h.left a At227.crossed
  rw [At227.size] at g
  exact h.alarm g.1 ⟨g.1.2.phase (by decide),g.2⟩ (by decide)

theorem report232 (h : Source x n 232) (hn : 0<n)
    (f : Has x (point n 232) 9 1) : Seen x n 713 := by
  have u := h.front hn f 0x113 (by decide +kernel) (by decide +kernel)
  have a : At232.initial.holds (run x (16*n)) (edge n) :=
    ⟨34,by decide,h.window u⟩
  have g := verified h.left a At232.crossed
  rw [At232.size] at g
  exact h.alarm g.1 ⟨g.1.2.phase (by decide),g.2⟩ (by decide)

end Rule30.CanalClimb.Rush
