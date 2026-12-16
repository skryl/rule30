import Rule30.TrackChimeCrankTiming
import Rule30.QuickLibrarySteerHeard

namespace Rule30.TrackChime.Crossbar
open Rule30.DoubleRelay.Bobbin.Track hiding frame
open Rule30.DoubleRelay.Bobbin
open Rule30.HiddenTile.Ivy.Fifo (Word)
open Rule30.Quick.Seven.Library
open Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 1024
set_option maxRecDepth 6000
open Spindle (P)
open Weave (Machine State)

/-! An exact scaling law for arbitrary Latch payloads.
Adding a multiple of 2^k zeroes to the input preserves the
original computation for k sweeps, with a halving suffix. -/

def stretch (s : State) (n : Nat) : State := (s.1,s.2++Z n)

theorem blank (U : Word) (p q : Bool) (n : Nat) :
    (Latch.machine U).walk p q (Z (2*n))=(q,Z n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ,show 2*n+2=2+2*n by omega,Z_add,Machine.append]
    change (let x := (Latch.machine U).walk p q [false,false]
            let y := (Latch.machine U).walk p x.1 (Z (2*n))
            (y.1,x.2++y.2))=_
    rw [show (Latch.machine U).walk p q [false,false]=(q,[false]) by
      cases p <;> cases q <;> rfl]
    dsimp only
    rw [ih,Z,Z,List.replicate_succ]
    rfl

theorem one (U : Word) (s : State) (n : Nat) :
    (Latch.machine U).turn (stretch s (2*n))=stretch ((Latch.machine U).turn s) n := by
  simp only [stretch,Machine.turn,Machine.append,blank]

theorem scale (U : Word) (s : State) (n k : Nat) :
    (Latch.machine U).state (stretch s (2^k*n)) k=
    stretch ((Latch.machine U).state s k) n := by
  induction k generalizing n with
  | zero => rw [Nat.pow_zero,Nat.one_mul];rfl
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_assoc,Machine.state,ih (n:=2*n),one,Machine.state]

end Rule30.TrackChime.Crossbar
