import Rule30.CompassBellPortAperture

/-!
At every ordinary time the same address selects a finite part of
the message and a pair of stationary contacts on its left. Reading
the taps instead gives the same answer without a waiting interval.
Neither implementation removes the address controller.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Port.Signal
open Pulse (Word)
open Plan (Target)
open Ruler (frame)
open StationGap (Reads)

def listen (d : Word) (x : Row) (j t : Nat) :=
  let k := 6*j
  panel d k (frame x t) ∧
    (0<Port.gap d k → Reads (run x t) (-↑(margin d)+↑t-↑(Port.gap d k/2:Nat)) (Port.gap d k))

theorem link (d : Word) (x : Row) (j t : Nat) :
    listen d x j t ↔ matchTo d (6*j) (frame x t) := by
  rw [listen,Port.split]
  simp only [StationGap.at_time]
  simp only [StationGap.interval]

variable (p : Target) (w : Word)

theorem hearing (t : Nat) :
    listen (tag p w) (initial p w) (whereAt p w t) t ↔
      contact (limit p w) (initial p w) t=true := by
  rw [link,contact,calibrated,whereAt,alarm]
  have f : frame (initial p w) t=frame (master (tag p w)) (date p 0 w+t) := by
    rw [initial,encoded,Ruler.add]
  rw [f,raw_profile]

theorem pair :
    Halts CTS.next p.marked (CTS.initial p.prog w) ↔
      ∃ t, listen (tag p w) (initial p w) (whereAt p w t) t := by
  rw [correct]
  exact exists_congr fun t => (hearing p w t).symm

end Rule30.Rotor.Front.Pair.Compass.Bell.Port.Signal
