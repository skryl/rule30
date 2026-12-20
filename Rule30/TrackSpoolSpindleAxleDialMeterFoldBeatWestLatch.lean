import Rule30.TrackSpoolSpindleAxleDialMeterFoldBeatWestShift

/-!
A signed result controls the adjacent outgoing channel. The cell
on ray 22 at age eight is captured only for a high command result.
Every four ticks, high copies that stored digit and low erases it.
-/
namespace Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
open Rule30.Transit.West
open Carrier (ray)
open Packet (Has)
set_option maxRecDepth 5600
set_option maxHeartbeats 3500000

def cap (b v : Bool) := (if b then 3 else 110) + 128*v.toNat

theorem form : ∀q:Fin 256, forward q.val 12=
    cap (q.val.testBit 0) (q.val.testBit 0 && (forward q.val 8).testBit 7) := by
  decide +kernel

theorem latch : ∀b v, forward (cap b v) 4=cap b (b && v) := by decide +kernel

variable {x : Row} {t n : Nat} {w : Script} {b : Bool}

def inlet (x : Row) (t : Nat) := ray x (t+8) 22

theorem Released.window (h : Released x t b) (k : Nat) :
    Has (ray x (t+(12+4*k))) 15 8 (cap b (b && inlet x t)) := by
  induction k with
  | zero =>
    have a := form ⟨pack (ray x t),bound _⟩
    have f := h.launch 8 7 (by decide)
    have i := packed (ray x t) 0 (by decide)
    rw [show (15:Int)+↑(0:Nat)=15 by decide,h.held.value] at i
    change (forward (pack (ray x t)) 8).testBit 7=inlet x t at f
    dsimp only at a
    rw [i,f] at a
    rw [←a]
    exact h.launch 12
  | succ k ih =>
    have a := h.propagate (by omega) ih 4
    rw [latch,show (b && (b && inlet x t))=(b && inlet x t) by cases b<;>rfl,
      show t+(12+4*k)+4=t+(12+4*(k+1)) by omega] at a
    exact a

theorem Released.channel (h : Released x t b) (k : Nat) :
    ray x (t+(12+4*k)) 22=(b && inlet x t) := by
  have a := h.window k 7 (by decide)
  have f : ∀u v,(cap u v).testBit 7=v := by decide +kernel
  rw [f] at a
  exact a.symm

end Rule30.TrackSpool.Spindle.Axle.Dial.Meter.Fold.Drive.Beat.West
