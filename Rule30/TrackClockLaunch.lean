import Rule30.TrackClockHalt

namespace Rule30.TrackClock

open DoubleRelay.Bobbin.Track
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass.Queue
open HiddenTile.Ivy.Fifo (Word line config cursor)
open ForwardLoom.Spur
set_option Elab.async false

variable {p : CTS.Program} {w P : Word} {k i j t n a b : Nat}

/-- The external launches and moving reads differ by a rank-dependent
local delay. The detector can use either set of strobe pulses. -/
def starts (p : CTS.Program) (w : Word) (k : Nat) :=
  (panel p).P * (Walker.hands p w.length ((code p).row w) k).elapsed

theorem elapsed (p : CTS.Program) (w : Word) (k : Nat) :
    strobes p w k = starts p w k + (panel p).P*skip (3*k) false := by
  rw [strobes,Walker.time,starts,Nat.mul_add]

theorem startsGap (p : CTS.Program) (w : Word) (k : Nat) :
    gap (starts p w) k=(panel p).P*(skip (3*k)
      (Walker.signal p w.length ((code p).row w) k) +
      2^(Walker.hands p w.length ((code p).row w) k).extent*
        body (production p (3*k) (Walker.signal p w.length ((code p).row w) k))) := by
  rw [gap,starts,starts,Walker.hands,Walker.advance]
  dsimp only
  rw [Nat.mul_add,Nat.add_sub_cancel_left]
  rfl

theorem startsLater (p : CTS.Program) (w : Word) (k : Nat) :
    starts p w k<starts p w (k+1) := by
  apply Nat.lt_of_sub_pos
  change 0<gap _ _
  rw [startsGap]
  apply Nat.mul_pos ((panel p).e.positive _)
  have := Nat.two_pow_pos (3*k)
  rw [skip]
  split <;> omega


theorem sameGap (p : CTS.Program) (w : Word) (k : Nat) :
    gap (strobes p w) k %7=gap (starts p w) k %7 := by
  rw [strobes,difference,startsGap,wait,Nat.mul_add]
  rw [show 21*2^(3*k)=7*(3*2^(3*k)) by omega,←Nat.mul_assoc _ 7,
    Nat.mul_comm _ 7,Nat.mul_assoc,Nat.add_mul_mod_self_left]

theorem sameHit (p : CTS.Program) (w : Word) (k : Nat) :
    hit (starts p w) k ↔ hit (strobes p w) k := by
  simp only [hit,accepts,sameGap]

theorem same (p : CTS.Program) (w : Word) :
    reports (starts p w) ↔ reports (strobes p w) := by
  simp only [reports,sameHit]

theorem startFixed (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n)) :
    reports (starts Fixed.source (Fixed.input q s)) ↔ Halts (Two.step q) (Two.stopped q) s :=
  (same ..).trans (fixed q s)


end Rule30.TrackClock
