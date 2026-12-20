import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnTempoClock
import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatTurnTempoContact

/-!
Alternate updates and holds from a single eastern clock. The
terminal marker can change both data and direction.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
open Ruler (frame)
open Packet (Has)
set_option maxHeartbeats 1800000
set_option maxRecDepth 5800

def exec (s : Pulse.State) : Nat → Pulse.State
  | 0 => s
  | k+1 => op (exec s k)

variable {z : Row} {s : Pulse.State} {j : Int} {v : Bool} {r k n : Nat}

theorem go (h : Guard.Octet.Sweep z j) (u : k<128)
    (p : Has (frame z (96*k)) (j-195) 51 (trace s k)) (l : r≤96) :
    Has (frame z (96*k+r)) (j-195) 51 (Pulse.roll (trace s k) r) := by
  induction r with
  | zero => rw [Pulse.roll,Nat.add_zero];exact p
  | succ r ih =>
    have w := h (96*k+r) (by omega)
    rw [clock,show (6+(96*k+r))%96=(6+r)%96 by omega] at w
    have g := (ih (by omega)).append (m:=2) (b:=clock (6+r)) (by
      rw [show j-195+↑(51:Nat)=j-144 by omega];exact w)
    have a := Dial.advance (b:=51) g 1 (by decide)
    rw [←Ruler.add,Nat.add_assoc] at a
    intro m q
    rw [Pulse.roll,Nat.testBit_mod_two_pow]
    simp only [q,decide_true,Bool.true_and]
    exact a m q

theorem through (h : Guard.Octet.Sweep z j) (p : Has z (j-195) 51 (seed s)) (l : k≤128) :
    Has (frame z (96*k)) (j-195) 51 (trace s k) := by
  induction k with
  | zero => rw [Nat.mul_zero,Ruler.origin,(edges s).1];exact p
  | succ k ih =>
    have g := go h (by omega) (ih (by omega)) (r:=96) (by omega)
    rw [show 96*k+96=96*(k+1) by omega] at g
    rw [←show Pulse.roll (trace s k) 96=trace s (k+1) from returns s ⟨k,by omega⟩]
    exact g

theorem step (h : Guard.Octet.Sweep z j) (p : Has z (j-195) 51 (seed s)) :
    Has (frame z 12288) (j-195) 51 (seed (op s)) := by
  have g := through h p (k:=128) (by decide)
  rw [(edges s).2] at g
  exact g

theorem ongoing (h : Guard.Octet.Timing z j n v) (p : Has z (j-195) 51 (seed s)) (l : k≤n) :
    Has (frame z (12288*k)) (j-195) 51 (seed (exec s k)) := by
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


theorem sample (h : Guard.Octet.Sweep z j) (p : Has z (j-195) 51 (seed s)) :
    Has (frame z 42) (j-195) 5 s.bits := by
  have u := through h p (k:=0) (by decide)
  have a := go h (by decide) u (r:=42) (by decide)
  rw [(edges s).1] at a
  exact a.replace (by decide) (normal s.en s.lo s.dir s.hi)

theorem early (h : Guard.Octet.Timing z j n v) (p : Has z (j-195) 51 (seed s)) (l : k<n) :
    Has (frame z (12288*k+42)) (j-195) 5 (exec s k).bits := by
  have a : Guard.Octet.Sweep (frame z (12288*k)) j := by
    intro t e
    rw [←Ruler.add]
    have u := h.drive (12288*k+t) (by omega)
    rw [clock,show (6+(12288*k+t))%96=(6+t)%96 by omega] at u
    exact u
  rw [Ruler.add]
  exact sample a (ongoing h p (by omega))

theorem visit (h : At z j (128*n) v) (p : Has (frame z 102) (j-195) 51 (seed s)) (l : k≤n) :
    Has (frame z (144+12288*k)) (j-195) 5 (bits (exec s k) (decide (k=n)) v) := by
  have d := Guard.Octet.start h
  by_cases b : k=n
  · subst k
    rw [decide_eq_true rfl,show 144+12288*n=poll (128*n)+42 by unfold poll;omega]
    apply last h
    rw [show poll (128*n)=102+12288*n by unfold poll;omega,Ruler.add]
    exact ongoing d p (Nat.le_refl _)
  have g := early d p (k:=k) (by omega)
  rw [←Ruler.add,show 102+(12288*k+42)=144+12288*k by omega] at g
  simpa [bits,gap,decide_eq_false b,Pulse.State.bits] using g

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.Turn.Tempo
