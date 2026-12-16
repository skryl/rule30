import Rule30.TrackChimePulseRace

/-! Online scheduling with two vertical probes, no tap function and no
initial polarity lookup. The counters and locations are still external. -/
namespace Rule30.TrackChime.Pulse.Pair
open HiddenTile.Ivy.Fifo (Word)
open DoubleRelay.Bobbin.Track hiding frame
open ForwardLoom.Spur
open Walker (Hands)
open Cycle (Board)
set_option Elab.async false
set_option maxHeartbeats 1500000

variable (P w : Word) (x : Row) (m : Nat)

def sample (i : Nat) (v : Hands) :=
  race x (due P w i v*scale m) (span P w m i)

def walk : Nat → Hands
  | 0 => ⟨0,3*(TrackTriplet.init w).length⟩
  | i+1 =>
    let v := walk i
    Walker.advance (Latch.table P) i v (sample P w x m i v)

def start (i : Nat) := due P w i (walk P w x m i)*scale m
def data (i : Nat) := sample P w x m i (walk P w x m i)
def report (i : Nat) := finish (start P w x m i) (span P w m i)
def trace (t : Nat) := ∃i,data P w x m i=true ∧ report P w x m i=t

theorem windows (i : Nat) :
    start P w x m i+73400320+2*span P w m i<other (start P w x m i) (span P w m i) ∧
    other (start P w x m i) (span P w m i)+73400320+2*span P w m i<report P w x m i := by
  have := long P w m i
  unfold other report finish
  omega

variable {P w} {H : Prop} (a : Board P w)
    (h : Latch.Emitter P w H) (g : Octet.Armed a.x) (l : wide a m) (e : a.R=73400320)
include h g l e

theorem synced (i : Nat) : walk P w a.x m i=schedule a m i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [walk,schedule]
    rw [ih]
    have z : sample P w a.x m i (schedule a m i)=look a m i (schedule a m i) :=
      (winner a m h g l e i).trans (read a m h g l i).symm
    rw [z]

theorem readPair (i : Nat) : data P w a.x m i=TrackTriplet.samples P w i := by
  rw [data,synced m a h g l e]
  exact winner a m h g l e i

theorem fromClock (i : Nat) : start P w a.x m i=tick a m i := by
  rw [start,synced m a h g l e]
  rfl

theorem next {i j : Nat} (f : i<j) : report P w a.x m i<start P w a.x m j := by
  rw [report,fromClock m a h g l e,fromClock m a h g l e]
  exact separated a m h g l f

theorem aligned (i : Nat) :
    report P w a.x m i%35=TrackTriplet.arrival P w (adjust w) i%35 := by
  have z := phase a m h g l i
  unfold cross at z
  rw [report,finish,fromClock m a h g l e]
  omega

end Rule30.TrackChime.Pulse.Pair
