import Rule30.CopperSoloSeed

/-! The external reader uses the initial input and one ordinary Rule 30 sample per command. Fixed phase-dependent waiting preserves its bit and keeps sampling times strictly increasing. -/
namespace Rule30.Copper.Solo
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass hiding gap
open HiddenTile.Ivy.Fifo (Word cursor line)
open Track (High)
open Track.Latch (machine Emitter initial seed table)
open Track.Latch.Clock (trace)
open Track.Latch.Bell (Tuned tick weight Adj valid Honest dates)
open TrackClock (gap starts strobes)
open ForwardLoom.Spur (heads)
open ForwardLoom.B75
open Rondo (Slot)
open Track.Latch.Bell (pin epoch rounds)
set_option Elab.async false
set_option maxRecDepth 6200

variable {P v : Word} {H : Prop} {i j k : Nat}

open ForwardLoom.Spur.Walker (Hands)
open ForwardLoom.Spur

variable (p : CTS.Program) (w : Word)

def moment (i : Nat) (s : Hands) := Queue.launch 0 w+s.elapsed+Queue.skip (3*i) false+pause i
def tickAt (i : Nat) (s : Hands) := (plate p w).P*moment w i s+1
def tap (i : Nat) := (plate p w).tap (3*i+1)
def probe (i : Nat) (s : Hands) :=
  run ((installation p).row w) (tickAt p w i s) (tap p w i+↑(tickAt p w i s))

def hands : Nat → Hands
  | 0 => ⟨0,3*w.length⟩
  | i+1 => let u := hands i
           Walker.advance p i u (probe p w i u)

def sample (i : Nat) := probe p w i (hands p w i)
def time (i : Nat) := tickAt p w i (hands p w i)
def position (i : Nat) := tap p w i+↑(time p w i)

theorem raw (i : Nat) : sample p w i=run ((installation p).row w)
    (time p w i) (position p w i) := rfl

theorem physical (i : Nat) (s : Hands) : probe p w i s=
    (plate p w).stream (Queue.launch 0 w+s.elapsed+Queue.skip (3*i) false) (tap p w i) := by
  rw [probe,origin,TrackOrigin.literalRow]
  have e := (plate p w).periodic (Queue.launch 0 w+s.elapsed+Queue.skip (3*i) false)
    (3*i+2) (waits (i%8)) (tap p w i) ((plate p w).decreasing (by omega))
  rw [(plate p w).fromSeed] at e
  exact e

theorem reads {s : Hands} (h : Walker.obeys p w i s) :
    probe p w i s=heads p w i := by
  rw [physical,h.1]
  apply Bool.eq_iff_iff.mpr
  unfold tap
  rw [Queue.Lamp.head,heads]
  cases line p w i <;> simp

theorem same (e : line p w i≠[]) :
    hands p w i=Walker.hands p w.length ((Queue.code p).row w) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have l : line p w i≠[] := by
      intro z
      apply e
      rw [HiddenTile.Ivy.Fifo.tick,z]
      rfl
    rw [hands,Walker.hands,ih l]
    rw [reads _ _ (Walker.follows p w i l)]
    exact congrArg _ (Walker.true_bit p w i l).symm

theorem actual (e : line p w i≠[]) : sample p w i=heads p w i := by
  rw [sample,same _ _ e,reads _ _ (Walker.follows p w i e)]

theorem strict (i : Nat) : time p w i<time p w (i+1) := by
  rw [time,time,tickAt,tickAt]
  apply Nat.add_lt_add_right
  apply Nat.mul_lt_mul_of_pos_left _ ((plate p w).e.positive _)
  rw [moment,moment,hands,Walker.advance,TrackClock.margin]
  dsimp only
  have m := bounded i
  have := Nat.two_pow_pos (3*i)
  omega

end Rule30.Copper.Solo
