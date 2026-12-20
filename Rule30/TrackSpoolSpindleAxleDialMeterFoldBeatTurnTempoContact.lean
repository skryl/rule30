import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnTempo

/-!
Use the whole final width of the normalizer, including the rays
past its first 16-bit output. The low contact is guaranteed on
17 rays and the high contact on 35.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
open Ruler (frame)
open Packet (Has agree)
open Weighted (chunk)
set_option maxHeartbeats 4200000
set_option maxRecDepth 10500

def tail (v : Bool) := chunk 160 (front v) (travel v)
def meet (s : Pulse.State) (v : Bool) :=
  chunk (51+(tail v).1) (Plan.Packed.join 1 51 (seed s) (tail v).2) 14

theorem seen : ∀p b d a v : Bool,let s : Pulse.State := ⟨p,b,d,a⟩
    5≤(meet s v).1 ∧ agree 5 (meet s v).2 (bits s true v)=true := by decide +kernel

theorem normal : ∀p b d a : Bool,let s : Pulse.State := ⟨p,b,d,a⟩
    agree 5 (Pulse.roll (seed s) 42) s.bits=true := by decide +kernel

variable {z : Row} {j : Int} {n : Nat} {v : Bool} {s : Pulse.State}

theorem arrive (h : At z j n v) :
    Has (frame z (poll n)) (j-144) (tail v).1 (tail v).2 := by
  induction n generalizing z with
  | zero =>
    obtain ⟨l,_⟩ := contact v
    have u := clip h.enter (travel v) (by omega)
    rw [←Ruler.add,show 12*v.toNat+3*travel v=poll 0 by cases v <;> rfl] at u
    exact u
  | succ n ih =>
    rw [show poll (n+1)=96+poll n by unfold poll;omega,Ruler.add]
    exact ih h.next

theorem last (h : At z j n v) (p : Has (frame z (poll n)) (j-195) 51 (seed s)) :
    Has (frame z (poll n+42)) (j-195) 5 (bits s true v) := by
  obtain ⟨l,u⟩ := seen s.en s.lo s.dir s.hi v
  have g := p.append (m:=(tail v).1) (b:=(tail v).2)
    (by rw [show j-195+↑(51:Nat)=j-144 by omega];exact arrive h)
  rw [Ruler.add]
  exact (clip g 14 (Nat.lt_of_lt_of_le (by decide : 0<5) l)).replace l u

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
