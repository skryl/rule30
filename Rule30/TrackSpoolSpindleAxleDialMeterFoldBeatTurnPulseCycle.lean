import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnPulseClock
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnPulseWrite

/-!
The idle clock repeatedly reads and updates a signed counter.
A real pulse at the last visit changes the final enable bit.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Pulse
open Ruler (frame)
open Packet (Has)
set_option maxHeartbeats 1800000
set_option maxRecDepth 5800

def exec (s : State) : Nat → State
  | 0 => s
  | k+1 => (exec s k).write

def sample (s : State) (n k : Nat) (v : Bool) :=
  (exec s k).release (decide (k=n)) v

variable {z : Row} {s : State} {j : Int} {v : Bool} {r k n : Nat}

theorem go (h : Guard.Octet.Sweep z j) (u : k<128)
    (p : Has (frame z (96*k)) (j-195) 51 (trace s k)) (l : r≤96) :
    Has (frame z (96*k+r)) (j-195) 51 (roll (trace s k) r) := by
  induction r with
  | zero => rw [roll,Nat.add_zero];exact p
  | succ r ih =>
    have w := h (96*k+r) (by omega)
    rw [clock,show (6+(96*k+r))%96=(6+r)%96 by omega] at w
    have g := (ih (by omega)).append (m:=2) (b:=clock (6+r)) (by
      rw [show j-195+↑(51:Nat)=j-144 by omega];exact w)
    have a := Dial.advance (b:=51) g 1 (by decide)
    rw [←Ruler.add,Nat.add_assoc] at a
    intro m q
    rw [roll,Nat.testBit_mod_two_pow]
    simp only [q,decide_true,Bool.true_and]
    exact a m q

theorem through (h : Guard.Octet.Sweep z j) (p : Has z (j-195) 51 s.seed) (l : k≤128) :
    Has (frame z (96*k)) (j-195) 51 (trace s k) := by
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin,(edges s).1];exact p
  | succ k ih =>
    have g := go h (by omega) (ih (by omega)) (r:=96) (by omega)
    rw [show 96*k+96=96*(k+1) by omega] at g
    rw [←show roll (trace s k) 96=trace s (k+1) from returns s ⟨k,by omega⟩]
    exact g

theorem step (h : Guard.Octet.Sweep z j) (p : Has z (j-195) 51 s.seed) :
    Has (frame z 12288) (j-195) 51 s.write.seed := by
  have g := through h p (k:=128) (by decide)
  rw [(edges s).2] at g
  exact g

theorem ongoing (h : Guard.Octet.Timing z j n v) (p : Has z (j-195) 51 s.seed) (l : k≤n) :
    Has (frame z (12288*k)) (j-195) 51 (exec s k).seed := by
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin,exec];exact p
  | succ k ih =>
    have a : Guard.Octet.Sweep (frame z (12288*k)) j := by
      intro t e
      rw [←Ruler.add]
      have u := h.drive (12288*k+t) (by omega)
      rw [clock,show (6+(12288*k+t))%96=(6+t)%96 by omega] at u
      exact u
    rw [Nat.mul_succ,Ruler.add,exec]
    exact step a (ih (by omega))

theorem visit (h : At z j (128*n) v) (p : Has (frame z 102) (j-195) 51 s.seed) (l : k≤n) :
    Has (frame z (144+12288*k)) (j-195) 5 (sample s n k v).bits := by
  have d := Guard.Octet.start h
  have g := (ongoing d p l).append (m:=16) (b:=Parity.phase (decide (k=n)) v)
    (by rw [show j-195+↑(51:Nat)=j-144 by omega];exact d.phase k l)
  obtain ⟨r,w⟩ := seen (exec s k).en (exec s k).lo (exec s k).dir (exec s k).hi (decide (k=n)) v
  have a := (clip g 14 (Nat.lt_of_lt_of_le (by decide : 0<5) r)).replace r w
  rw [←Ruler.add,←Ruler.add,show 102+(12288*k+3*14)=144+12288*k by omega] at a
  exact a

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Pulse
